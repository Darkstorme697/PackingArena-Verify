"""The obvious packings: the pieces of a regular tiling that fall in the container, laid straight or along
a simple slope. They come out as tight as they can be, with their exact size.

Seen along the slope b/a, and magnified sqrt(a² + b²) times, the corners of all the pieces are whole
numbers. A packing can always slide until it touches the left and the bottom of the container, so there are
few places where the tiling can start: each one is tried, and gives the size that n pieces need, for every
n at once.

This is for pieces and containers made of unit squares, and for the tan as a container. row_search.py has other ones, for
the convex containers.
tools/obvious_packings.py writes the records.
"""

from __future__ import annotations

import json
from fractions import Fraction as F
from functools import cache, partial
from heapq import nsmallest
from itertools import product
from math import sqrt

from . import row_search
from .fillings import AUTHOR, _cells, _turned
from .records import CREDIT_SLOTS, RECORD_FORMAT, value_interval
from .rows import certificate

H = F(1, 2)
SLOPES = ((1, 0), (1, 1), (2, 1), (3, 1))
FIELD = {1: "Q", 2: "Q(sqrt2)", 5: "Q(sin72)", 10: "Q(sqrt2,sin72)"}  # by a² + b²

# The size that a point (x, y) of a packing asks for is the greatest value of the linear forms on it. A notch, at
# (u, v) times the size, asks for min(x/u, y/v). A container is anchored where the packing can slide to its side:
# there the packing begins at 0; elsewhere the container is centred, and the packing starts at a multiple of the step.
# The T stands on its bar here: half a turn from its place in FORMAT.md.
CONTAINERS = {
    "square": {"area": 1, "box": (1, 1), "forms": [(1, 0), (0, 1)]},
    "tan": {"area": H, "box": (1, 1), "forms": [(1, 1)]},
    "domino": {"area": 2, "box": (2, 1), "forms": [(H, 0), (0, 1)]},
    "l-tromino": {"area": 3, "box": (2, 2), "forms": [(H, 0), (0, H)], "notches": [(1, 1)]},
    "t-tetromino": {"area": 4, "box": (3, 2), "forms": [(F(2, 3), 0), (F(-2, 3), 0), (0, H)], "notches": [(H, 1), (-H, 1)], "steps": (F(1, 4), None)},
    "cross": {"area": 5, "box": (3, 3), "forms": [(F(2, 3), 0), (F(-2, 3), 0), (0, F(2, 3)), (0, F(-2, 3))],
              "notches": [(H, H), (-H, H), (H, -H), (-H, -H)], "steps": (H, H)},
}


@cache
def tilings(piece):
    """[(w, shift, h, pieces)]: the pieces of a cell of each tiling, as (x, y, orientation), repeated at every
    i·(w, 0) + j·(shift, h). A cell has one piece, or one and the same upside down."""
    shapes = [shape for shape, *_rest in _turned(piece)]
    out = []
    for pair in (False, True) if len(shapes) == 4 else (False,):
        area = len(shapes[0]) * (1 + pair)
        for h in (h for h in range(1, area + 1) if area % h == 0):
            w = area // h
            for shift in range(w):
                def cell(x, y):
                    return (x - y // h * shift) % w, y % h
                first = {cell(x, y) for x, y in shapes[0]}
                if len(first) < len(shapes[0]):
                    continue
                if not pair:
                    out.append((w, shift, h, [(0, 0, 0)]))
                    continue
                for x0, y0 in product(range(w), range(h)):
                    if not first & (second := {cell(x + x0, y + y0) for x, y in shapes[2]}) and len(second) == len(first):
                        out.append((w, shift, h, [(0, 0, 0), (x0, y0, 2)]))
    return out


def _along(a, b, x, y):
    return a * x - b * y, b * x + a * y


def _basis(p, q):
    """(w, shift, h) of the lattice of two whole vectors."""
    while q[1]:
        k = p[1] // q[1]
        p, q = q, (p[0] - k * q[0], p[1] - k * q[1])
    w = abs(q[0])
    p = p if p[1] > 0 else (-p[0], -p[1])
    return w, p[0] % w, p[1]


@cache
def _outline(piece, orientation, a, b):
    """The unit squares of the piece along the slope, each as its four corners."""
    shape = _turned(piece)[orientation][0]
    return [[_along(a, b, x + u, y + v) for u, v in ((0, 0), (1, 0), (1, 1), (0, 1))] for x, y in shape]


def _in_notch(piece, orientation, a, b, u, v, gap):
    """The greatest min(x/u, y/v + gap) on the piece."""
    best = None
    for square in _outline(piece, orientation, a, b):
        points = [(F(x) / u, F(y) / v + gap) for x, y in square]
        for (x, y), (x2, y2) in zip(points, points[1:] + points[:1]):
            values = [min(x, y)]
            if (x - y) * (x2 - y2) < 0:  # the diagonal crosses this side
                values.append(x + (x2 - x) * (x - y) / ((x - y) - (x2 - y2)))
            best = max(values + ([best] if best is not None else []))
    return best


def _parts(piece, container, a, b, pieces):
    """For each piece of a cell: its place, its orientation, what the forms and the notches ask for at (0, 0), and its lowest corner."""
    about, steps = CONTAINERS[container], CONTAINERS[container].get("steps", (None, None))
    for x, y, k in pieces:
        corners = [p for square in _outline(piece, k, a, b) for p in square]
        forms = [(u, v, max(u * p + v * q for p, q in corners)) for u, v in about["forms"]]
        notches = [(u, v, max(F(p) / u for p, _q in corners), max(F(q) / v for _p, q in corners)) for u, v in about.get("notches", ())]
        yield (*_along(a, b, x, y), k, forms, notches, [min(p[i] for p in corners) if steps[i] is None else None for i in (0, 1)])


def _starts(steps, w, h):
    """Where the tiling can start, once the places that give the same tiling are left out."""
    x, y = (step or 1 for step in steps)
    return [(i * x, j * y) for i in range(int(w / x)) for j in range(int(h / y))]


def layouts(piece, container, n_max):
    """[(size, where)], with n as the index, from 1 to n_max: the least size, and how it is reached."""
    about = CONTAINERS[container]
    steps = about.get("steps", (None, None))
    if n_max < 1:
        return []
    best, asked = [(float("inf"), None)] * (n_max + 1), {}
    width = 1.2 * sqrt(n_max * len(_cells(piece)[0]) / about["area"]) + 3
    for (a, b), (index, (w, shift, h, pieces)) in product(_directions(container), enumerate(tilings(piece))):
        root = sqrt(a * a + b * b)
        big = _basis(_along(a, b, w, 0), _along(a, b, shift, h))
        parts = [(x, y, k, *([tuple(map(float, f)) for f in some] for some in (forms, notches)), low)
                 for x, y, k, forms, notches, low in _parts(piece, container, a, b, pieces)]
        for start in _starts(steps, big[0], big[2]):
            x1, y1 = map(float, start)
            sizes, most = [], min(width, best[n_max][0]) * root  # a larger size is of no use
            reach = [side * most for side in about["box"]]
            for x0, y0, k, forms, notches, low in parts:
                for x, y in _places(big, x0 + x1, y0 + y1, low, reach):
                    size = max([u * x + v * y + d for u, v, d in forms])
                    if size > most:
                        continue
                    for i, (u, v, p, q) in enumerate(notches):
                        if x / u + p > size and y / v + q > size:
                            key = piece, k, a, b, i, y / v - x / u
                            if key not in asked:
                                asked[key] = float(_in_notch(piece, k, a, b, *about["notches"][i], F(key[-1])))
                            size = max(size, x / u + asked[key])
                    sizes.append(size)
            sizes = nsmallest(n_max, sizes)
            for n, size in enumerate(sizes, 1):
                if size / root < best[n][0] - 1e-9:
                    best[n] = size / root, (a, b, index, start)
    return best


def _directions(container):
    """The slopes, on both sides and with the quarter turns. The square looks the same from all of them."""
    out = [(a, s * b) for a, b in SLOPES for s in ((1, -1) if b else (1,))]
    if container in ("square", "cross"):
        return out
    return list(dict.fromkeys(d for a, b in out for d in ((a, b), (-b, a), (-a, -b), (b, -a))))


def _places(lattice, x0, y0, low, reach):
    """The points of a tiling that may fall in the container."""
    w, shift, h = lattice
    (left, right), (bottom, top) = ((-v, r) if v is not None else (-r / 2, r / 2) for v, r in zip(low, reach))
    j = -int((y0 - bottom) // h)
    while (y := y0 + j * h) <= top:
        x = x0 + j * shift
        x -= int((x - left) // w) * w
        while x <= right:
            yield x, y
            x += w
        j += 1


def _text(q, square):
    """q / sqrt(square), as FORMAT.md § 2 writes it."""
    if square == 1 or not q:
        return str(q)
    q = F(q) / square
    sign, top = "-" if q < 0 else "", abs(q.numerator)
    return sign + ("" if top == 1 else "%d*" % top) + "sqrt(%d)" % square + ("" if q.denominator == 1 else "/%d" % q.denominator)


def coordinates(piece, container, n, where):
    """The certificate of one of the layouts."""
    a, b, index, start = where
    about, square = CONTAINERS[container], a * a + b * b
    w, shift, h, pieces = tilings(piece)[index]
    big = _basis(_along(a, b, w, 0), _along(a, b, shift, h))
    reach = [side * (1.2 * sqrt(n * len(_cells(piece)[0]) / about["area"]) + 3) * sqrt(square) for side in about["box"]]
    found = []
    for x0, y0, k, forms, notches, low in _parts(piece, container, a, b, pieces):
        for x, y in _places(big, x0 + start[0], y0 + start[1], low, reach):
            size = max(F(u) * x + F(v) * y + d for u, v, d in forms)
            for u, v, _p, _q in notches:
                size = max(size, F(x) / u + _in_notch(piece, k, a, b, u, v, F(y) / v - F(x) / u))
            found.append((size, x, y, k))
    found = nsmallest(n, found)
    size = found[-1][0]
    # The slope as FORMAT.md has it: quarters, then at most half of one.
    quarter = next(q for q, (c, s) in enumerate(((a, b), (b, -a), (-a, -b), (-b, a))) if c >= abs(s))
    c, s = ((a, b), (b, -a), (-a, -b), (-b, a))[quarter]
    turn = {0: None, 1: "sqrt(%d)-%d" % (square, c), -1: "%d-sqrt(%d)" % (c, square)}[s]  # SLOPES has no other
    out = []
    for _size, x, y, k in found:
        _shape, u, v, own = _turned(piece)[k]
        u, v = _along(a, b, u, v)
        x, y, q = x + u, y + v, own + quarter
        if container == "t-tetromino":
            x, y, q = -x, size / 2 - y, q + 2
        place = {"x": _text(F(x), square), "y": _text(F(y), square)}
        if turn:
            place["turn"] = turn
        if q % 4 and piece not in ("square", "cross"):
            place["quarter"] = q % 4
        out.append(place)
    return {"field": FIELD[square], "side": _text(size, square), "placements": out, "credit": dict(AUTHOR)}


def _size(best):
    return float(sum(value_interval(best["value"]))) / 2


def better(folder, piece, container, rowed=None):
    """(path, record) of each record of the folder of a family that an obvious packing improves, or that has none.
    A smaller packing of more pieces takes the place of the one of a record, with the same author.
    rowed: what row_search.search gives, when it is known, for at least as many pieces."""
    records = [(path, json.loads(path.read_text(encoding="utf-8"))) for path in folder.glob("*.json")]
    records = {r["case"]["n"]: (path, r) for path, r in records}
    still = [n for n, (_path, r) in records.items() if not {"proved", "fills"} & set(r.get("best", ()))]
    tiled = layouts(piece, container, max(still, default=0)) if container in CONTAINERS and _cells(piece) else None
    if rowed is None and row_search.knows(piece, container) and still:
        rowed = row_search.search(piece, container, max(still))
    in_rows = rowed and row_search.fills_in(piece, container)
    if in_rows:  # each other case has its packing in rows
        for n in range(1, len(rowed)):
            case = {"piece": piece, "container": container, "n": n}
            if n not in records:
                records[n] = folder / ("%d.json" % n), {"format": RECORD_FORMAT, "case": case, "credits": dict.fromkeys(CREDIT_SLOTS)}
    more, least = None, float("inf")
    for n, (path, record) in sorted(records.items(), reverse=True):
        best = record.get("best")
        size, new, mine = _size(best) if best else float("inf"), None, float("inf")
        if not {"proved", "fills"} & set(best or ()):
            if tiled:
                mine, write = tiled[n][0], partial(coordinates, piece, container, n, tiled[n][1])
            if rowed:
                if rowed[n][0] < mine - 1e-9:
                    mine, write = rowed[n][0], partial(_in_rows, piece, container, n, rowed[n])
            if mine < min(size, least + 2e-9) - 1e-9:
                if best is None and not any(record["credits"].values()) and in_rows:
                    continue  # rows.py has it
                size, new = mine, {"trivial": True, "certificate": write()}
            elif (best or tiled or rowed) and least < size - 1e-9:
                who = {} if more.get("trivial") else more.get("found") or more["proved"]
                who = {k: who[k] for k in ("name", "date", "sources", "ai") if k in who}
                if who and more["sources"] != [AUTHOR]:
                    who.setdefault("sources", more["sources"])
                cut = {k: v for k, v in more["certificate"].items() if k != "note"}
                size, new = least, {**({"found": who} if who else {"trivial": True}), "certificate": dict(cut, placements=cut["placements"][:n])}
        if new:
            best = {"value": new["certificate"]["side"], **new, "sources": [dict(AUTHOR)]}
            yield path, dict(record, best=best)
        if best and "certificate" in best and size < least:
            more, least = best, size


def _in_rows(piece, container, n, packing):
    return dict(certificate(row_search.written(piece, container, n, packing)), credit=dict(AUTHOR))
