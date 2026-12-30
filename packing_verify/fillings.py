"""The cases whose pieces fill the container exactly. The areas alone prove them optimal: there is
nothing to look for, and each one has its record from the start.

They are found from the shapes, for any family:

    * a shape fills itself, and k x k copies of a triangle fill the same triangle, k times larger;
    * BASES has the few others that are written by hand;
    * between shapes made of unit squares, each whole size is searched on the grid;
    * if k pieces P fill the container Q, and m pieces Q the container C, then k·m pieces P fill C.

A new shape, or a new family, needs nothing here: tools/fill_containers.py writes its records, and the
check of the data refuses a folder where one of them is missing.
"""

from __future__ import annotations

import json
from collections import defaultdict
from functools import cache
from itertools import islice, product
from math import isqrt

from .numbers import FIELDS, NotInFieldError, evaluate
from .records import CREDIT_SLOTS, RECORD_FORMAT
from .shapes import SHAPES, Disc, container_shape, piece_parts
from .verify import check_certificate, rotation

Q = FIELDS["Q"]
AUTHOR = {"name": "Packing Arena"}  # as a source
WRITER = {"name": "Yanis Gomes"}  # of the coordinates of these packings and of the obvious ones: the owner of the site

BASES = {
    ("semicircle", "circle", 2): {"side": "1", "placements": [{"x": "0", "y": "0"}, {"x": "0", "y": "0", "quarter": 2}]},
    ("quarter-circle", "semicircle", 2): {"side": "1", "placements": [{"x": "0", "y": "0"}, {"x": "0", "y": "0", "quarter": 1}]},
    ("tan", "tan", 2): {"field": "Q(sqrt2)", "side": "sqrt(2)", "placements": [
        {"x": "sqrt(2)/2", "y": "0", "quarter": 2, "turn": "sqrt(2)-1"}, {"x": "0", "y": "sqrt(2)/2", "quarter": 1, "turn": "sqrt(2)-1"}]},
    ("tan", "square", 2): {"side": "1", "placements": [{"x": "1/2", "y": "1/2"}, {"x": "1/2", "y": "1/2", "quarter": 2}]},
    ("triangle", "hexagon", 6): {"field": "Q(sqrt3)", "side": "1", "placements": [
        {"x": x, "y": sign + y, "quarter": quarter} for sign, up, down in (("", 3, 1), ("-", 1, 3))
        for x, y, quarter in (("1/2", "sqrt(3)/6", down), ("0", "sqrt(3)/3", up), ("-1/2", "sqrt(3)/6", down))]},
}

SEARCHED = 400  # cells: beyond, a container is only cut into smaller ones
STEPS = 200_000  # of one search
RECTANGLE = 64  # cells of the rectangles that are searched; the larger ones are cut


# ----------------------------------------------------------------------------
# on the grid


@cache
def _itself(shape):
    """(field, x, y, quarter): where the piece is when it fills its own container."""
    for field in FIELDS.values():
        try:
            parts, (hull, _notches) = piece_parts(shape, field), container_shape(shape, 1, field)
        except NotInFieldError:
            continue
        if isinstance(hull, Disc):
            return field, field(0), field(0), 0
        for quarter in range(4):
            c, s = rotation(quarter, field(0))
            corners = [(c * x - s * y, s * x + c * y) for part in parts for x, y in part]
            x, y = (min(p[i] for p in hull) - min(p[i] for p in corners) for i in (0, 1))
            try:
                place = {"x": _text(x), "y": _text(y), "quarter": quarter}
            except ValueError:  # not this quarter: the right one has a short expression
                continue
            if check_certificate({"piece": shape, "container": shape, "n": 1}, {"field": field.name, "side": "1", "placements": [place]}).valid:
                return field, x, y, quarter
    raise ValueError("the %s does not fill itself" % shape)


@cache
def _cells(shape):
    """The unit squares of a shape that is made of them, from the corner of its box, and this corner."""
    try:
        hull, notches = container_shape(shape, 1, Q)
    except NotInFieldError:
        return None
    if isinstance(hull, Disc) or any(a[0] != b[0] and a[1] != b[1] for a, b in zip(hull, hull[1:] + hull[:1])):
        return None
    left, low, right, top = (f(p[i] for p in hull).rational() for f in (min, max) for i in (0, 1))
    if (right - left).denominator != 1 or (top - low).denominator != 1:
        return None

    def cut(x, y):
        return any(min(p[0] for p in n) <= x < max(p[0] for p in n) and min(p[1] for p in n) <= y < max(p[1] for p in n) for n in notches)

    return frozenset((x, y) for x in range(int(right - left)) for y in range(int(top - low)) if not cut(left + x, low + y)), left, low


@cache
def _turned(piece):
    """The piece in its orientations: (cells from the corner of its box, its reference point from there, quarter)."""
    cells, left, low = _cells(piece)
    _field, x, y, quarter = _itself(piece)
    x, y, out = x.rational() - left, y.rational() - low, {}
    for q in range(4):
        a0, b0 = (min(z[i] for z in cells) for i in (0, 1))
        shape = tuple(sorted((a - a0, b - b0) for a, b in cells))
        out.setdefault(shape, (x - a0, y - b0, (quarter + q) % 4))
        cells, x, y = [(-b - 1, a) for a, b in cells], -y, x
    return [(shape, *rest) for shape, rest in out.items()]


def _balance(cells):
    """On a chessboard, how many more white cells than black ones."""
    return sum(1 - 2 * ((x + y) % 2) for x, y in cells)


def _hopeless(piece, cells):
    """Is there no way to cover the cells, by their number, or by their colours on a chessboard?"""
    unit = _cells(piece)[0]
    n, rest = divmod(len(cells), len(unit))
    each, all_ = abs(_balance(unit)), abs(_balance(cells))
    return bool(rest) or all_ > n * each or (each and (n * each - all_) % (2 * each) != 0)


def _search(piece, cells):
    """The pieces that cover the cells exactly, as (x, y, orientation), or None. The first empty cell
    comes first, along the shorter side: the dead ends are then close to each other."""
    if _hopeless(piece, cells):
        return None
    wide = max(x for x, _y in cells) > max(y for _x, y in cells)
    key = (lambda z: z) if wide else (lambda z: (z[1], z[0]))
    firsts = [min(shape, key=key) for shape, *_rest in _turned(piece)]
    shapes = [[(a - u, b - v) for a, b in shape] for (shape, *_rest), (u, v) in zip(_turned(piece), firsts)]
    order, free, stack, i, k = sorted(cells, key=key), set(cells), [], 0, 0
    for _step in range(STEPS):
        while i < len(order) and order[i] not in free:
            i += 1
        if i == len(order):
            return [(order[j][0] - firsts[k][0], order[j][1] - firsts[k][1], k) for j, k in stack]
        x, y = order[i]
        while k < len(shapes) and not all((x + a, y + b) in free for a, b in shapes[k]):
            k += 1
        if k < len(shapes):
            free.difference_update((x + a, y + b) for a, b in shapes[k])
            stack.append((i, k))
            k = 0
        elif stack:
            i, k = stack.pop()
            x, y = order[i]
            free.update((x + a, y + b) for a, b in shapes[k])
            k += 1
        else:
            return None
    return None


def _moved(pieces, x, y):
    return [(a + x, b + y, k) for a, b, k in pieces]


@cache
def _rectangle(piece, w, h):
    """The pieces that fill a rectangle, or None: in two smaller ones if it can be, or searched."""
    if w * h % len(_cells(piece)[0]):
        return None
    for cut in range(1, w // 2 + 1):
        if (one := _rectangle(piece, cut, h)) and (other := _rectangle(piece, w - cut, h)):
            return one + _moved(other, cut, 0)
    for cut in range(1, h // 2 + 1):
        if (one := _rectangle(piece, w, cut)) and (other := _rectangle(piece, w, h - cut)):
            return one + _moved(other, 0, cut)
    return _search(piece, list(product(range(w), range(h)))) if w * h <= RECTANGLE else None


@cache
def _grid(piece, container, size):
    """The pieces that fill the container of this whole size, or None if none were found."""
    unit = _cells(container)[0]
    cells = [(size * a + x, size * b + y) for a, b in unit for x in range(size) for y in range(size)]
    if _hopeless(piece, cells):
        return None
    if pieces := _cut(piece, unit, size, 0, 0, 0, []):
        return pieces
    # Around a smaller one of the same shape, then rectangles: 2 and 6 more for the L-tromino.
    for small in range(size - 1, 0, -1):
        if inner := _grid(piece, container, small):
            for i, j in product(range(4), repeat=2):
                x, y = i * (size - small), j * (size - small)
                if pieces := _cut(piece, unit, size, small, x, y, _moved(inner, x, y)):
                    return pieces
    return _search(piece, cells) if len(cells) <= SEARCHED else None


def _cut(piece, unit, size, small, x0, y0, pieces):
    """The container cut into rectangles that the pieces fill, but for a smaller one that has its corner at (x0, y0)."""
    xs, ys = (sorted({size * k for k in range(5)} | {o + small * k for k in range(5)}) for o in (x0, y0))
    inner = {(i, j) for i, x in enumerate(xs[:-1]) for j, y in enumerate(ys[:-1]) if small and ((x - x0) // small, (y - y0) // small) in unit}
    free = {(i, j) for i, x in enumerate(xs[:-1]) for j, y in enumerate(ys[:-1]) if (x // size, y // size) in unit}
    if not inner <= free:
        return None
    dead = set()

    def cover(free, pieces):
        if not free:
            return pieces
        if free in dead:
            return None
        i, j = min(free)
        for a in range(i + 1, len(xs)):
            for b in range(j + 1, len(ys)):
                block = set(product(range(i, a), range(j, b)))
                if not block <= free:
                    break
                if (part := _rectangle(piece, xs[a] - xs[i], ys[b] - ys[j])) and (found := cover(free - block, pieces + _moved(part, xs[i], ys[j]))):
                    return found
        dead.add(free)
        return None

    return cover(frozenset(free - inner), pieces)


# ----------------------------------------------------------------------------
# all the shapes


@cache
def _origins(n_max):
    """{(piece, container): {n: how it is filled}}, up to n_max pieces."""
    known = defaultdict(dict)
    for shape in SHAPES:
        known[shape, shape][1] = ("itself",)
        hull = container_shape(shape, 1, _itself(shape)[0])[0]
        if not isinstance(hull, Disc) and len(hull) == 3:
            known[shape, shape].update((k * k, ("triangles", k)) for k in range(2, isqrt(n_max) + 1))
    for (piece, container, n), _base in BASES.items():
        known[piece, container].setdefault(n, ("base",))
    squares = [shape for shape in SHAPES if _cells(shape)]
    for piece, container in product(squares, repeat=2):
        one, all_ = len(_cells(piece)[0]), len(_cells(container)[0])
        for size in range(1, isqrt(n_max * one // all_) + 1):
            if _grid(piece, container, size):
                known[piece, container].setdefault(all_ * size ** 2 // one, ("grid", size))
    grown = True
    while grown:
        grown = False
        for piece, middle, container in product(SHAPES, repeat=3):
            for k, m in product(list(known.get((piece, middle), ())), list(known.get((middle, container), ()))):
                if k * m <= n_max and k * m not in known[piece, container]:
                    known[piece, container][k * m] = ("through", middle, k, m)
                    grown = True
    return known


def filled(piece, container, n_max):
    """The numbers of pieces, up to n_max, that fill the container."""
    return sorted(_origins(n_max).get((piece, container), ()))


@cache
def _packing(piece, container, n, n_max):
    """(side, [(x, y, cosine, sine)]), in the smallest field that has them."""
    how = _origins(n_max)[piece, container][n]
    if how[0] == "base":
        base = BASES[piece, container, n]
        field = FIELDS[base.get("field", "Q")]
        return evaluate(base["side"], field), [
            (evaluate(p["x"], field), evaluate(p["y"], field), *rotation(p.get("quarter", 0), evaluate(p.get("turn", "0"), field))) for p in base["placements"]]
    if how[0] == "grid":
        _cells_of, left, low = _cells(container)
        out = []
        for x, y, k in _grid(piece, container, how[1]):
            _shape, u, v, quarter = _turned(piece)[k]
            out.append((Q(how[1] * left + x + u), Q(how[1] * low + y + v), *rotation(quarter, Q(0))))
        return Q(how[1]), out
    field, x0, y0, quarter = _itself(piece)
    c0, s0 = rotation(quarter, field(0))
    if how[0] == "itself":
        return field(1), [(x0, y0, c0, s0)]
    if how[0] == "triangles":
        (ax, ay), (bx, by), (cx, cy) = container_shape(container, 1, field)[0]
        out = []
        for i, j in product(range(how[1]), repeat=2):
            if i + j < how[1]:
                x, y = i * (bx - ax) + j * (cx - ax), i * (by - ay) + j * (cy - ay)
                out.append((x0 + x, y0 + y, c0, s0))
                if i + j < how[1] - 1:  # the one upside down, on the other side of the edge
                    out.append((bx + cx - x0 + x, by + cy - y0 + y, -c0, -s0))
        return field(how[1]), out
    _through, middle, k, m = how
    (size, inner), (side, outer) = _packing(piece, middle, k, n_max), _packing(middle, container, m, n_max)
    # From the container "middle" to the piece "middle", which has another frame.
    own, x0, y0, quarter = _itself(middle)
    field = max((size.field, side.field, own), key=lambda f: f.degree)
    if any(f not in (Q, field) for f in (size.field, side.field)):
        raise ValueError("%s and %s are in two fields" % (size.field.name, side.field.name))
    if own is not field:
        x0, y0 = field(x0.rational()), field(y0.rational())
    size, side, inner, outer = _into(field, size), _into(field, side), [[_into(field, v) for v in p] for p in inner], [[_into(field, v) for v in p] for p in outer]
    c0, s0 = rotation(-quarter % 4, field(0))
    inner = [_after((-size * x0, -size * y0, field(1), field(0)), p) for p in inner]
    inner = [_after((field(0), field(0), c0, s0), p) for p in inner]
    return size * side, [_after((size * x, size * y, c, s), p) for x, y, c, s in outer for p in inner]


def _into(field, number):
    return number if number.field is field else field(number.rational())


def _after(move, place):
    """The place of a piece once it is turned about (0, 0), then moved."""
    (x, y, c, s), (u, v, a, b) = move, place
    return x + c * u - s * v, y + s * u + c * v, c * a - s * b, s * a + c * b


def _text(number):
    """A number of Q, or of a field with one square root, as FORMAT.md § 2 writes it."""
    q = number.rational()
    if q is not None:
        return str(q)
    d = -number.field.minpoly[0]
    if number.field.degree != 2 or number.field.minpoly[1]:
        raise ValueError("%r has no short expression" % number)
    a, b = number.c
    root = ("" if abs(b.numerator) == 1 else "%d*" % abs(b.numerator)) + "sqrt(%s)" % d + ("" if b.denominator == 1 else "/%d" % b.denominator)
    return ("%s%s" % (a, "-" if b < 0 else "+") if a else "-" if b < 0 else "") + root


def coordinates(piece, container, n, n_max):
    """The certificate of a case that filled() gives."""
    side, places = _packing(piece, container, n, n_max)
    out = []
    for x, y, c, s in places:
        # The quarter turns first: what is left is at most half of one.
        quarter = max(range(4), key=lambda q: float((c, s, -c, -s)[q]))
        c, s = _after((x, y, *rotation(-quarter % 4, x.field(0))), (x.field(0), x.field(0), c, s))[2:]
        place = {"x": _text(x), "y": _text(y)}
        if s.sign():
            place["turn"] = _text(s / (1 + c))
        if quarter and piece not in ("circle", "square", "x-pentomino"):
            place["quarter"] = quarter
        out.append(place)
    return {"field": side.field.name, "side": _text(side), "placements": out, "credit": dict(WRITER)}


def missing(data):
    """(path, case, best) of each case that fills its container and has no record with this packing, in the folder data."""
    doc = json.loads((data / "families.json").read_text(encoding="utf-8"))
    for f in doc["families"]:
        for n in filled(f["piece"], f["container"], doc["n_max"]):
            path = data / "records" / f["id"] / ("%d.json" % n)
            best = json.loads(path.read_text(encoding="utf-8")).get("best", {}) if path.is_file() else {}
            if not ("fills" in best and "certificate" in best):
                yield path, {"piece": f["piece"], "container": f["container"], "n": n}, best


def complete(data):
    """(path, record) of each one that is missing. The value and the sources of a record that only had no coordinates stay."""
    n_max = json.loads((data / "families.json").read_text(encoding="utf-8"))["n_max"]
    for path, case, best in missing(data):
        certificate = coordinates(case["piece"], case["container"], case["n"], n_max)
        if "fills" not in best:
            best = {"value": certificate["side"], "trivial": True, "fills": True, "sources": [dict(AUTHOR)]}
        yield path, {"format": RECORD_FORMAT, "case": case, "best": dict(best, certificate=certificate), "credits": dict.fromkeys(CREDIT_SLOTS)}


def problems(data):
    """What the check of the folder data says of it."""
    names = ", ".join("%s, n = %d" % (path.parent.name, case["n"]) for path, case, _best in islice(missing(data), 5))
    return ["the pieces fill the container, and the record is missing (%s): run tools/fill_containers.py" % names] if names else []
