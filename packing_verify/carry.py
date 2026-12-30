"""What a proof says of other cases.

If k pieces P fit in the container Q, and n pieces Q in the container C, then k·n pieces P fit in C:

    v(P, C, k·n) <= v(P, Q, k) · v(Q, C, n)

where v is the smallest size. So a lower bound of the left side, divided by the size of a packing
for one factor, is a lower bound of the other factor. 16 circles in a square are 8 circles in each
half of it: what is proved of them is one more proof about 8 circles in a domino. And 9 octagons in
a square have a circle each. A lower bound also holds for more pieces. The value of a free container
(free.py) grows like the square of its size: v is then its square root.

The record of the other case then has the credit of the proof, with "from": the case that it is
about, and "through": the packings that lead there. Such a credit is never written by hand: carry()
computes them all from the other ones, tools/add_deposit.py at each deposit, and the check of the
data refuses any other. For the same thing, the credit goes to the first proof published, whatever
its author said of these pieces. A case without a record gets one for its lower bound alone.
"""

from __future__ import annotations

import copy
import json
import math
from collections import defaultdict
from functools import cache
from typing import NamedTuple

from . import rows, store
from .free import ONE
from .records import CREDIT_SLOTS, CUTS, RECORD_FORMAT, area_side, beats_area, compare_values, is_exact, known_digits, value_interval
from .shapes import FREE

GAP = "0.000001"  # as for a deposit, one more digit of the same bound is not another one
SAME = 1e-11  # floating point: the exact comparison comes after
DIGITS = 12


class Contradiction(ValueError):
    """A proof says that a packing on file does not exist: one of the two is wrong."""


class Bound(NamedTuple):
    size: float
    date: str
    steps: tuple  # cases of the packings that lead here
    origin: tuple  # case of the proof


def key_of(case):
    return case["piece"], case["container"], case["n"]


def case_of(key):
    return dict(zip(("piece", "container", "n"), key))


def name_of(case):
    return "%s in %s, n = %d" % (case["piece"], case["container"], case["n"])


def _size(key, value):
    """A size in floating point, from the value of a case."""
    return math.sqrt(value) if key[1] in FREE else float(value)


def _quotient(value, origin, key, sizes):
    """The value of a case, from the one of the proof about `origin` and the values of the packings that lead there: [(case, value)]."""
    if origin[1] in FREE:
        sizes = [(v if c[1] in FREE else "(%s)*(%s)" % (v, v)) for c, v in sizes]
        exact = "(%s)/(%s)" % (value, "*".join("(%s)" % v for v in sizes))
        return exact if key[1] in FREE else "sqrt(%s)" % exact
    return "(%s)/(%s)" % (value, "*".join("(%s)" % v for _case, v in sizes))


def _rank(bound):
    """Of two bounds with the same size, the one of the first proof published: "2026-10" is after "2026-10-03".
    Then the closest case: 15 squares for 5 L's, and not 14."""
    return (bound.date + "-99-99")[:10] if bound.date else "9999", len(bound.steps), -bound.origin[2], bound.origin, bound.steps


def _better(new, old):
    if old is None or new.size > old.size * (1 + SAME):
        return True
    return new.size > old.size * (1 - SAME) and _rank(new) < _rank(old)


def _proof(record):
    """(value, credit): what is proved about the case of the record itself, or None."""
    best, bound = record.get("best", {}), record["credits"].get("lower_bound")
    proved = best.get("proved")
    if proved:
        # The optimum is a little below a decimal value, but not below the digits that a source gives.
        value = best["value"] if is_exact(best["value"]) else (known_digits(best) or "")[:-1]
        return (value, proved) if value else None
    return (bound["value"], bound) if bound else None


def _own(record):
    """The record without the credits that come from other cases."""
    new = dict(record, credits={slot: None if "from" in (credit or {}) else credit for slot, credit in record["credits"].items()})
    if "from" in record.get("best", {}).get("proved", {}):
        new["best"] = {k: v for k, v in record["best"].items() if k != "proved"}
    return new


def _useful(packings, m, room):
    """Those of these packings, {k: [(loss, ..., size), ...]}, that may say something of m pieces, the ones that lose the least first.
    m pieces take ceil(m / k) times k places: when most of the last ones are empty, that loses room too. No loss is under 1: no packing is
    smaller than its pieces."""
    most = m * room * room * (1 + 1e-9)  # a little more: the exact test comes after
    return sorted(x for k, some in packings.items() if k <= m and -(-m // k) * k < most for x in some if x[0] < room)


def _spread(proofs, sizes):
    """{key: Bound}: the best bound that comes to each case, on file or not, from the proofs about the
    other ones, if it says more than the areas. sizes: of the packings on file."""

    @cache
    def area(key):
        return _size(key, area_side(case_of(key)))

    # By P then k: (loss, Q, k, size). By C then n: (loss, D, n, size).
    into, holds = defaultdict(lambda: defaultdict(list)), defaultdict(lambda: defaultdict(list))
    for (p, q, k), size in sizes.items():
        loss = size / area((p, q, k))
        if q not in FREE:  # it is no piece
            into[p][k].append((loss, q, k, size))
        holds[q][k].append((loss, p, k, size))
    best, came = dict(proofs), {}
    waiting = list(proofs)
    while waiting:
        key = waiting.pop()
        bound = best[key]
        p, c, m = key
        # A packing that loses more room than the bound does says less than the areas.
        room = bound.size / area(key) * (1 + SAME)
        others = [((p, c, m + 1), 1.0, None)]
        others += [((q, c, -(-m // k)), size, (p, q, k)) for _loss, q, k, size in _useful(into[p], m, room)]
        others += [((p, d, -(-m // n)), size, (d, c, n)) for _loss, d, n, size in _useful(holds[c], m, room)]
        for other, size, step in others:
            if bound.origin == other or bound.size / size <= area(other) + float(GAP):
                continue
            new = Bound(bound.size / size, bound.date, bound.steps + (step,) if step else bound.steps, bound.origin)
            if _better(new, came.get(other)):
                came[other] = new
                if _better(new, best.get(other)):
                    best[other] = new
                    waiting.append(other)
    return came


def _takes(proof, own):
    """Does the credit go to this proof, rather than to the one that the record has? Only if it was published before."""
    date, other = proof.get("date") or "", own.get("date") or ""
    size = min(len(date), len(other))
    return "lean" not in own and date[:size] < other[:size]


def _written(value):
    """A decimal just below this expression."""
    low = value_interval(value, 96)[0]
    digits = str(int(low * 10 ** DIGITS)).rjust(DIGITS + 1, "0")
    return (digits[:-DIGITS] + "." + digits[-DIGITS:]).rstrip("0").rstrip(".")


def carry(records, n_max=0, in_rows=lambda case: None):
    """The records that change, {key: record}, once each one has what the proofs about the other ones
    say. records: {key: record}, all those of the data. A case without a record gets one, up to n_max
    pieces, with its packing in rows if in_rows(case) has one; a record that has nothing left is None."""
    now = dict(records)
    while True:
        changed = _carried(now, n_max, in_rows)
        now.update(changed)
        # A packing that comes from the rows leads to other cases in its turn.
        if not any(key not in records and r and "best" in r for key, r in changed.items()):
            return {key: r for key, r in now.items() if r != records.get(key)}


def _carried(records, n_max, in_rows):
    records = {key: r for key, r in records.items() if r}
    values = {**ONE, **{(part, piece, k): "1" for piece, parts in CUTS.items() for part, k in parts.items()}}
    values.update((key, r["best"]["value"]) for key, r in records.items() if "certificate" in r.get("best", {}))
    sizes = {key: _size(key, value_interval(value)[1]) for key, value in values.items()}
    own = {key: _own(r) for key, r in records.items()}
    proofs = {key: proof for key, r in own.items() if (proof := _proof(r))}
    start = {key: Bound(_size(key, value_interval(value)[0]), credit.get("date") or "", (), key) for key, (value, credit) in proofs.items()}
    new = dict(own)
    for key, bound in _spread(start, sizes).items():
        said = bound, own[bound.origin], proofs[bound.origin], [(s, values[s]) for s in bound.steps]
        if key in own:
            new[key] = _with(own[key], *said)
        elif key[2] <= n_max:
            record = _with({"format": RECORD_FORMAT, "case": case_of(key), "credits": dict.fromkeys(CREDIT_SLOTS)}, *said)
            packing = in_rows(case_of(key)) if record["credits"]["lower_bound"] else None
            new[key] = _with(packing, *said) if packing else record
    said = {key: r if "best" in r or any(r["credits"].values()) else None for key, r in new.items()}
    return {key: r for key, r in said.items() if r != records.get(key)}


def _with(record, bound, source, proof, sizes):
    """The record with what this bound says of it."""
    if "fills" in record.get("best", {}):
        return record  # no proof is needed
    value, credit = proof
    best, credits = dict(record.get("best", {})), dict(record["credits"])
    here = key_of(record["case"])
    # From a free container to another one, the value is another thing.
    sizes = [(case, size) for case, size in sizes if size != "1" or (bound.origin[1] in FREE) != (here[1] in FREE)]
    exact = _quotient(value, bound.origin, here, sizes) if sizes else value

    def carried(credit):
        new = {k: copy.deepcopy(credit[k]) for k in ("name", "date", "sources", "ai") if k in credit}
        new["from"] = source["case"]
        if bound.steps:
            new["through"] = [case_of(s) for s in bound.steps]
        return new

    side = compare_values(exact, best["value"]) if best else -1
    if side == 1:
        raise Contradiction("%s needs %s, and %s has a packing on file with %s" % (name_of(source["case"]), value, name_of(record["case"]), best["value"]))
    if side == 0:
        if "proved" not in best or _takes(credit, best["proved"]):
            best["proved"] = carried(credit)
            for slot in ("first_lean_proof", "best_proof"):
                if source["credits"].get(slot) and not credits[slot]:
                    credits[slot] = carried(source["credits"][slot])
            credits["lower_bound"] = None
    elif "proved" not in best:
        value, old = _written(exact) if sizes else value, credits["lower_bound"]
        if beats_area(record["case"], value):
            more = old and compare_values(value, "%s+%s" % (old["value"], GAP)) == 1
            as_good = old and compare_values(value, old["value"]) in (0, 1)
            if not old or more or (as_good and _takes(credit, old)):
                credits["lower_bound"] = dict(carried(credit), value=value)
    return dict(record, **({"best": best} if best else {}), credits=credits)


def problems(data):
    """What is wrong with the credits of the folder data that come from other cases."""
    try:
        changed = carry(load(data), n_max(data), rows.of(data))
    except Contradiction as e:
        return [str(e)]
    names = ", ".join(sorted(name_of(case_of(key)) for key in changed)[:5])
    return ["the credits with \"from\" are not those that the other records give (%s): run tools/carry_proofs.py" % names] if changed else []


def n_max(data):
    return json.loads((data / "families.json").read_text(encoding="utf-8"))["n_max"]


def load(data, see=None):
    """{key: record}: all the records of the folder data (a Path), without their coordinates (store.outlines)."""
    return {key_of(r["case"]): r for folder in sorted(data.glob("records/*")) for _n, r in sorted(store.outlines(folder, see).items())}
