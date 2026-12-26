"""The least obvious packing of each case: a piece of a regular tiling (tilings.py) or of the densest regular
arrangement (lattices.py), rows (row_search.py) or layers (layers.py), and what it changes in the records.
tools/obvious_packings.py writes them.
"""

from __future__ import annotations

import json
from functools import partial

from . import lattices, layers, row_search, tilings
from .fillings import AUTHOR
from .records import CREDIT_SLOTS, RECORD_FORMAT, check_published, check_record, is_exact, proved_value, value_interval
from .rows import certificate


def searched(piece, container):
    """The module with a long search for these packings, row_search or lattices, if any. Layers are at least as good as
    rows where they are known."""
    if lattices.knows(piece, container):
        return lattices
    return row_search if row_search.knows(piece, container) and not layers.knows(piece, container) else None


def knows(piece, container):
    return bool(tilings.knows(piece, container) or layers.knows(piece, container) or searched(piece, container))


def packings(piece, container, n_max, long=None):
    """[(size, a function that gives it as rows.py reads it)], with n as the index, or None when no obvious packing is known.
    long: what the long search gives, when it is known, for at least as many pieces."""
    if n_max < 1 or not knows(piece, container):
        return None
    module = searched(piece, container)
    ways = [(long or module.search(piece, container, n_max), module.written)] if module else []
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


def _is(value, size):
    """Is it this size? Five decimals tell it, and not less."""
    low, high = map(float, value_interval(value))
    return high - low < 2e-5 and low - 1e-9 <= size <= high + 1e-9


def _drawn(record, packing):
    """The record with the coordinates of an obvious packing of the same size, or None. Its credits do not change."""
    best, placed = record["best"], dict(certificate(packing), credit=dict(AUTHOR))
    value = best["value"] if is_exact(best["value"]) else proved_value(placed)
    out = dict(best, value=value, certificate=placed)
    if value != best["value"] and check_published(value, best["value"]):
        out["published"] = best["value"]
    record = dict(record, best=out)
    return record if check_record(record).ok else None


def fewer(best, n):
    """The best entry of a case of n pieces that this packing of more pieces gives: the same one without the last ones, by the same author."""
    nobody = {k: True for k in ("trivial", "unnamed") if k in best}
    who = {} if nobody else best.get("found") or best["proved"]
    who = {k: who[k] for k in ("name", "date", "sources", "ai") if k in who}
    if who and best["sources"] != [AUTHOR]:
        who.setdefault("sources", best["sources"])
    cut = {k: v for k, v in best["certificate"].items() if k != "note"}
    cut["placements"] = cut["placements"][:n]
    return {"value": proved_value(cut), **({"found": who} if who else nobody), "certificate": cut, "sources": [dict(AUTHOR)]}


def gives_way(old, best):
    """Does the packing of a case, old, give way to a packing of more pieces? One that is proved, or fills, cannot be larger."""
    return not {"proved", "fills"} & set(old) and _size(proved_value(best["certificate"])) < _size(old["value"]) - 1e-9


def better(folder, found):
    """(path, record) of each record of the folder of a family that an obvious packing improves, or that has none.
    A smaller packing of more pieces takes the place of the one of a record, with the same author. A record without
    coordinates gets those of an obvious packing of the same size.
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
                size, new = least, fewer(more, n)
        if new:
            best = {"value": proved_value(new["certificate"]), **new, "sources": [dict(AUTHOR)]}
            yield path, dict(record, best=best)
        elif best and "certificate" not in best and found and n < len(found) and _is(best["value"], found[n][0]):
            drawn = _drawn(record, found[n][1]())
            if drawn:
                best = drawn["best"]
                yield path, drawn
        if best and "certificate" in best and (size := _size(proved_value(best["certificate"]))) < least:
            more, least = best, size
