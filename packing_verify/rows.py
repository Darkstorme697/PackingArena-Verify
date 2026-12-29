"""The packings in rows of data/rows: obvious ones, for the cases that nobody has worked on. There are thousands of
them, and each one is a few rows, so they are written row by row, and not piece by piece (FORMAT.md § 4).

A packing in rows is only there until its case gets a record: store.write takes it out.
"""

from __future__ import annotations

import json
import re
from functools import lru_cache, partial
from pathlib import Path

from . import free, store
from .fillings import AUTHOR
from .records import CREDIT_SLOTS, RECORD_FORMAT, fills, record_path

ROWS_FORMAT = "packing-arena-rows-1"
MAX_BYTES = 10_000_000  # of a file: it has all the cases of a family


def parts(packing):
    """The rows of each direction, with this direction: the packing itself when there is one."""
    return packing.get("parts", [packing])


def certificate(packing):
    """The certificate of a packing in rows, piece by piece."""
    out = []
    for part in parts(packing):
        along = part.get("along", ["1", "0"])
        for x, y, quarter, count, step in part["rows"]:
            for k in range(count):
                place = {"x": _moved(x, k * step, along[0]), "y": _moved(y, k * step, along[1])}
                if "turn" in part:
                    place["turn"] = part["turn"]
                if quarter:
                    place["quarter"] = quarter
                out.append(place)
    return {"field": packing.get("field", "Q"), "side": packing["side"], "placements": out}


def _moved(x, k, along):
    """x + k * along, short: "5/2+sqrt(3)", and not "1/2+sqrt(3)+2"."""
    if not k or along == "0":
        return x
    if along != "1":
        return "%s%s%d*%s" % (x, "-" if along[0] == "-" else "+", k, along.lstrip("-"))
    first = re.match(r"(-?\d+)(?:/(\d+)|\.(\d+))?(?=[+-]|$)", x)
    if not first:
        return "%d%s%s" % (k, "" if x[0] == "-" else "+", x)
    whole, low, decimals = first.groups()
    ones = int(low or 10 ** len(decimals or ""))
    top = int(whole + (decimals or "")) + k * ones
    rest = x[first.end():]
    if not top and rest:
        return rest.lstrip("+")
    size = str(abs(top))
    if low:
        size += "/" + low
    elif decimals:
        size = size.rjust(len(decimals) + 1, "0")
        size = size[:-len(decimals)] + "." + size[-len(decimals):]
    return ("-" if top < 0 else "") + size + rest


def record_of(case, packing):
    """The record that a packing in rows stands for."""
    placed = certificate(packing)
    best = {"value": placed["side"], "trivial": True, **({"fills": True} if fills(case, placed["side"]) else {}), "sources": [dict(AUTHOR)], "certificate": placed}
    return {"format": RECORD_FORMAT, "case": case, "best": best, "credits": dict.fromkeys(CREDIT_SLOTS)}


@lru_cache(maxsize=None)
def _lines(path, _changed):
    """{n: the line of its packing}: reading them all takes 50 ms, and one deposit needs one."""
    return store.read_rows(path)[1]


def _packing(path, n):
    """path: the one of the record."""
    rows = store.rows_path(path.parent)
    line = _lines(rows, rows.stat().st_mtime_ns).get(n) if rows.is_file() else None
    return line and json.loads(line)


def on_file(data, case):
    """The record of a case, from its file or from data/rows, or from another container for a free one; None when it has none,
    or is not covered."""
    path = record_path(Path(data), case)
    if path is None:
        return None
    return free.smallest(store.read(path) if path.is_file() else in_rows(path, case), case, partial(on_file, data))


def in_rows(path, case):
    """The record that data/rows has for a case, or None. path: the one that its own file would have."""
    packing = _packing(path, case["n"])
    return packing and record_of(case, packing)


def of(data):
    """What carry() asks: the packing of a case that has no file, as a record, or None."""
    def found(case):
        path = record_path(Path(data), case)
        return path and free.smallest(in_rows(path, case), case, partial(on_file, data))

    return found


def write(path, doc):
    """One packing on each line."""
    head = {k: v for k, v in doc.items() if k != "packings"}
    store.write_rows(path, json.dumps(head)[:-1] + ', "packings": [', [json.dumps(p, separators=(",", ":")) for p in doc["packings"]])


def problems(data):
    """What is wrong with the files of data/rows, but for the packings themselves: checking each one takes a while,
    and is done for a file that is given by its name."""
    families = json.loads((data / "families.json").read_text(encoding="utf-8"))
    known, out = {f["id"]: f for f in families["families"]}, []
    for path in sorted(data.glob("rows/*.json")):
        if path.stat().st_size > MAX_BYTES:
            out.append("%s: larger than %d bytes" % (path.name, MAX_BYTES))
        doc, family = json.loads(path.read_text(encoding="utf-8")), known.get(path.stem)
        packings = doc.get("packings", [])
        ns = [p["n"] for p in packings]
        if not family or [doc.get(k) for k in ("format", "piece", "container")] != [ROWS_FORMAT, family["piece"], family["container"]]:
            out.append("%s: not the rows of a family" % path.name)
        elif ns != sorted(set(ns)) or not ns or not 1 <= ns[0] <= ns[-1] <= families["n_max"]:
            out.append("%s: each n once, in order, up to %d" % (path.name, families["n_max"]))
        elif any(sum(row[3] for part in parts(p) for row in part["rows"]) != p["n"] for p in packings):
            out.append("%s: a packing has not its n pieces" % path.name)
        else:
            recorded = {int(record.stem) for record in data.glob("records/%s/*.json" % path.stem)}
            out += ["%s, n = %d: there is a record too: run tools/obvious_packings.py" % (path.stem, n) for n in ns if n in recorded]
    return out
