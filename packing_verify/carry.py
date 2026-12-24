"""What a proof says of other pieces.

A domino is two squares: where n dominoes fit, 2n squares fit. So a container that is too small
for 2n squares is too small for n dominoes. A lower bound for the squares is one for the dominoes,
and proves them optimal when they reach it. The record of the dominoes then has the credit of the
proof, with "from": the case that it is about. Such a credit is never written by hand: carry()
computes it, tools/add_deposit.py at each deposit, and the check of the data refuses any other.
"""

from __future__ import annotations

import copy
import json

from .records import CUTS, beats_area, compare_values, cut_cases, is_exact, known_digits, record_path

GAP = "0.000001"  # as for a deposit, one more digit of the same bound is not another one


class Contradiction(ValueError):
    """A proof says that a packing on file does not exist: one of the two is wrong."""


def name_of(case):
    return "%s in %s, n = %d" % (case["piece"], case["container"], case["n"])


def cases_made_of(case):
    """The cases that a proof about this one says something of."""
    return [{"piece": piece, "container": case["container"], "n": case["n"] // parts[case["piece"]]}
            for piece, parts in CUTS.items() if case["piece"] in parts and case["n"] % parts[case["piece"]] == 0]


def _proof(record):
    """(value, credit): what is proved about the case of the record itself, or None."""
    best, bound = record["best"], record["credits"].get("lower_bound")
    proved = best.get("proved")
    if proved and "from" not in proved:
        # The optimum is a little below a decimal value, but not below the digits that a source gives.
        value = best["value"] if is_exact(best["value"]) else (known_digits(best) or "")[:-1]
        return (value, proved) if value else None
    return (bound["value"], bound) if bound and "from" not in bound else None


def _strongest(case, read):
    found = None
    for smaller in cut_cases(case):
        record = read(smaller)
        proof = record and _proof(record)
        if proof and (found is None or compare_values(proof[0], found[0]) == 1):
            found = (*proof, record, smaller)
    return found


def _takes(proof, own):
    """Does the credit go to this proof, rather than to the one that the record has? It goes to the first
    one published, whatever its author said of these pieces. "2026-10" is not before "2026-10-03"."""
    date, other = proof.get("date") or "", own.get("date") or ""
    size = min(len(date), len(other))
    return "lean" not in own and (own["name"] == proof["name"] or date[:size] < other[:size])


def carry(record, read):
    """The record with what the proofs about the parts of its pieces say; read(case) gives the record
    of a case, or None. For the same thing, the credit goes to the first one published."""
    new = copy.deepcopy(record)
    best, credits = new["best"], new["credits"]
    if "from" in best.get("proved", {}):
        del best["proved"]
    for slot, credit in credits.items():
        if "from" in (credit or {}):
            credits[slot] = None
    found = None if "fills" in best else _strongest(new["case"], read)
    if found:
        value, proof, source, case = found

        def carried(credit):
            new = {k: copy.deepcopy(credit[k]) for k in ("name", "date", "sources") if k in credit}
            new.setdefault("sources", copy.deepcopy(source["best"]["sources"]))
            return dict(new, **{"from": case})

        side, bound = compare_values(value, best["value"]), credits["lower_bound"]
        if side == 1:
            raise Contradiction("%s needs %s, and %s has a packing on file with %s" % (name_of(case), value, name_of(new["case"]), best["value"]))
        if side == 0:
            if "proved" not in best or _takes(proof, best["proved"]):
                best["proved"] = carried(proof)
                for slot in ("first_lean_proof", "best_proof"):
                    if source["credits"].get(slot) and not credits[slot]:
                        credits[slot] = carried(source["credits"][slot])
        elif "proved" not in best and beats_area(new["case"], value):
            more = bound and compare_values(value, "%s+%s" % (bound["value"], GAP)) == 1
            as_good = bound and compare_values(value, bound["value"]) in (0, 1)
            if not bound or more or (as_good and _takes(proof, bound)):
                credits["lower_bound"] = dict(carried(proof), value=value)
    return record if new == record else new


def reader(data, changed=()):
    """read(case) for the folder data (a Path), with these records in place of the files."""
    changed = {json.dumps(r["case"], sort_keys=True): r for r in changed}

    def read(case):
        key = json.dumps(case, sort_keys=True)
        if key not in changed:
            path = record_path(data, case)
            changed[key] = json.loads(path.read_text(encoding="utf-8")) if path and path.is_file() else None
        return changed[key]

    return read


def check_carried(rep, record, data):
    """Does the record have what the other proofs say of it, and nothing else?"""
    try:
        if carry(record, reader(data, [record])) != record:
            rep.error("", "the credits with \"from\" are not those that the other records give: run tools/carry_proofs.py")
    except Contradiction as e:
        rep.error("", str(e))
