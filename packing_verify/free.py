"""The two free containers, any ellipse and any triangle (DIMENSIONS in shapes.py), whose area is what counts.

A circle is an ellipse, an equilateral triangle and a tan are triangles. So the packings in these three containers are packings
in a free one, by the same people. They are read from there, and never written twice: a case of a free container has a
record of its own only for a smaller packing, or for what is proved of it.
"""

from __future__ import annotations

import re
from itertools import count

from .numbers import enclose_expression, parse_published
from .records import CREDIT_SLOTS, RECORD_FORMAT, compare_values, fills, is_truncated, proved_value
from .shapes import FREE

HOLDS = {"any-ellipse": ("circle",), "any-triangle": ("triangle", "tan")}
AREA = {"circle": "", "triangle": "*sqrt(3)/4", "tan": "/2"}  # the value of the free container is the square of the size of these ones, with this after it
# What the container of size 1 that holds one of size 1 is worth, for carry.py.
ONE = {(held, container, 1): "1" + AREA[held] for container, all_of_them in HOLDS.items() for held in all_of_them}
PLAIN = re.compile(r"[0-9]+(\.[0-9]+)?", re.ASCII)


def _square(size, after=""):
    """The square of a size, with a factor after it. src/lib/free.ts of the site has to write the same: the statement of a proof has it."""
    factor = size if PLAIN.fullmatch(size) else "(%s)" % size
    return "%s*%s%s" % (factor, factor, after)


def _digits(value, after):
    """The digits that all the squares of a value known by its first digits have, with a factor after them."""
    low, high = parse_published(value)
    low, high = enclose_expression(_square(str(low), after))[0], enclose_expression(_square(str(high), after))[1]
    places = next(k for k in count() if int(low * 10 ** (k + 1)) != int(high * 10 ** (k + 1)))
    digits = str(int(low * 10 ** places)).rjust(places + 1, "0")
    return (digits[:-places] + "." + digits[-places:] if places else digits) + "+"


def entry(best, case):
    """The best entry of a case of a free container that a packing gives, from the one of the same pieces in the container of
    `case`. What is proved there says nothing here."""
    who = {k: best[k] for k in ("trivial", "unnamed", "found") if k in best}
    if not who:  # its source only says who proved it
        who["found"] = {k: v for k, v in best["proved"].items() if k in ("name", "date", "sources", "ai")}
    after, placed = AREA[case["container"]], best.get("certificate")
    if not placed:
        return {"value": (_digits if is_truncated(best["value"]) else _square)(best["value"], after), **who, "sources": best["sources"]}
    size, unit = proved_value(placed), placed.get("unit", "1")
    new = {k: placed[k] for k in ("field",) if k in placed}
    new["side"] = _square(size, after)
    if case["container"] == "circle":
        new["axis"] = size
    else:
        new.update(base=size, foot="(%s)/2" % size if case["container"] == "triangle" else "0")
    if "placements" in placed:
        new["placements"] = placed["placements"] if unit == "1" else [
            {k: "(%s)/(%s)" % (v, unit) if k in "xy" else v for k, v in p.items()} for p in placed["placements"]]
    if "credit" in placed:
        new["credit"] = placed["credit"]
    return {"value": new["side"], **who, "sources": best["sources"], "certificate": new}


def smallest(own, case, get):
    """The record of a case: its own one, or none, with the packing of another container if this one is smaller. get(case): the
    record of any other case, or None."""
    if case["container"] not in FREE:
        return own
    best = own.get("best") if own else None
    for container in HOLDS[case["container"]]:
        other = dict(case, container=container)
        there = (get(other) or {}).get("best")
        new = there and entry(there, other)
        if new and (best is None or compare_values(new["value"], best["value"]) == -1):
            best = new
    if own and best is own.get("best"):
        return own
    if best is None:
        return own
    if fills(case, best["value"]):
        best["fills"] = True
    return {"format": RECORD_FORMAT, "case": case, "best": best, "credits": own["credits"] if own else dict.fromkeys(CREDIT_SLOTS)}
