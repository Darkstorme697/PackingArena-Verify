"""The least obvious packing of each case: a piece of a regular tiling (tilings.py), rows (row_search.py) or layers
(layers.py), and what it changes in the records. tools/obvious_packings.py writes them.
"""

from __future__ import annotations

import json
from functools import partial

from . import layers, row_search, tilings
from .fillings import AUTHOR
from .records import CREDIT_SLOTS, RECORD_FORMAT, proved_value, value_interval
from .rows import certificate


def searched(piece, container):
    """Does row_search have the least rows? Layers are at least as good where they are known."""
    return row_search.knows(piece, container) and not layers.knows(piece, container)


def knows(piece, container):
    return tilings.knows(piece, container) or layers.knows(piece, container) or row_search.knows(piece, container)


def packings(piece, container, n_max, rowed=None):
    """[(size, a function that gives it as rows.py reads it)], with n as the index, or None when no obvious packing is known.
    rowed: what row_search.search gives, when it is known, for at least as many pieces."""
    if n_max < 1 or not knows(piece, container):
        return None
    if rowed is None and searched(piece, container):
        rowed = row_search.search(piece, container, n_max)
    ways = [(rowed, row_search.written)] if rowed else []
    if tilings.knows(piece, container):  # the pieces all lie the same way: the simplest one comes first
        ways.insert(0, (tilings.layouts(piece, container, n_max), tilings.written))
    if layers.knows(piece, container):
        ways.append((layers.search(piece, container, n_max), layers.written))
    out = [None]
    for n in range(1, n_max + 1):
        least = None
        for found, written in ways:
            if least is None or found[n][0] < least[0] - 1e-9:
                least = found[n][0], partial(written, piece, container, n, found[n])
        out.append(least)
    return out


def _size(value):
    """The least that a value stands for: "8.48+" may be 8.48."""
    return float(value_interval(value)[0])


def better(folder, found):
    """(path, record) of each record of the folder of a family that an obvious packing improves, or that has none.
    A smaller packing of more pieces takes the place of the one of a record, with the same author.
    found: what packings gives, or None. The cases without a record have theirs in data/rows."""
    records = [(path, json.loads(path.read_text(encoding="utf-8"))) for path in folder.glob("*.json")]
    records = {r["case"]["n"]: (path, r) for path, r in records}
    if found and records:
        any_case = next(iter(records.values()))[1]["case"]
        for n in range(1, len(found)):
            if n not in records:
                records[n] = folder / ("%d.json" % n), {"format": RECORD_FORMAT, "case": {**any_case, "n": n}, "credits": dict.fromkeys(CREDIT_SLOTS)}
    more, least = None, float("inf")
    for n, (path, record) in sorted(records.items(), reverse=True):
        best = record.get("best")
        size, new = _size(best["value"]) if best else float("inf"), None
        if not {"proved", "fills"} & set(best or ()):
            mine = found[n][0] if found and n < len(found) else float("inf")
            if mine < min(size, least + 2e-9) - 1e-9:
                if best is None and not any(record["credits"].values()):
                    continue  # data/rows has it
                size, new = mine, {"trivial": True, "certificate": dict(certificate(found[n][1]()), credit=dict(AUTHOR))}
            elif (best or found) and least < size - 1e-9:
                nobody = {k: True for k in ("trivial", "unnamed") if k in more}
                who = {} if nobody else more.get("found") or more["proved"]
                who = {k: who[k] for k in ("name", "date", "sources", "ai") if k in who}
                if who and more["sources"] != [AUTHOR]:
                    who.setdefault("sources", more["sources"])
                cut = {k: v for k, v in more["certificate"].items() if k != "note"}
                size, new = least, {**({"found": who} if who else nobody), "certificate": dict(cut, placements=cut["placements"][:n])}
        if new:
            best = {"value": proved_value(new["certificate"]), **new, "sources": [dict(AUTHOR)]}
            yield path, dict(record, best=best)
        if best and "certificate" in best and (size := _size(proved_value(best["certificate"]))) < least:
            more, least = best, size
