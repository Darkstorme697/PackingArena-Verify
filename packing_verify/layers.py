"""The obvious packings in layers: rows of pieces laid along one side of the container or another, one after the other.

Along the short and the long sides of a tan, what a layer leaves free is a smaller tan. So the least size for n pieces
comes from the ones for less pieces: a layer of m pieces needs a tan that is long enough for it, and what is under it
needs one that has room for n - m pieces.

Along the two directions of a rectangle, what a row of triangles leaves free is a smaller rectangle; the L, the T and the
cross are cut in rectangles, some rows across all of them first.
"""

from __future__ import annotations

import math
from collections import defaultdict
from fractions import Fraction as F
from functools import cache

from .fillings import _cells
from .numbers import FIELDS
from .row_search import EPS, HEIGHTS, _band, _ends, _pieces, _quarter, _runs, text

ROOT2, RISE = math.sqrt(2), math.sqrt(3) / 2
UP, LONG = {"along": ["0", "1"]}, {"along": ["-sqrt(2)/2", "sqrt(2)/2"], "turn": "sqrt(2)-1"}
IN_RECTANGLES = ("square", "domino", "l-tromino", "t-tetromino", "x-pentomino")
H = F(1, 2)


def knows(piece, container):
    return piece in HEIGHTS and container == "tan" or piece == "triangle" and container in IN_RECTANGLES


def search(piece, container, n_max):
    """What written needs, with n as the index: the least size for n pieces, then how."""
    return _in_tan(piece, n_max) if container == "tan" else _in_rectangles(container, n_max)


def written(piece, container, n, found):
    """n pieces of a packing that search gives, as rows.py reads it."""
    return _write_tan(piece, n, found) if container == "tan" else _write_rectangles(container, n, found)


def _packing(field, side, parts):
    """parts: {a direction: [(x, y, quarter, count, step)]}, None for the one of the axes."""
    parts = [{**dict(how), "rows": rows} for how, rows in sorted(parts.items(), key=lambda p: len(p[0])) if rows]
    head = {"side": text(side), **({} if field.name == "Q" else {"field": field.name})}
    return {**head, **parts[0]} if len(parts) == 1 else {**head, "parts": parts}


def _key(how):
    return tuple((k, tuple(v) if isinstance(v, list) else v) for k, v in how.items())


def _row(m, up=True):
    """m triangles, one up and one down in turn, as row_search._strip gives them."""
    most, least = (m + 1) // 2, m // 2
    return (m, 0, (0, most), (0, least)) if up else (m, 0, (1, 1 + least), (0, most))


# ----------------------------------------------------------------------------
# a tan


def _corners(piece, what):
    """[(line, left, right)]: the ends of a layer, on the lines between its rows."""
    if piece != "triangle":
        return _ends(piece, what)
    _n, _x, (a, b), (c, d) = what
    low = [x for x, there in ((a, b > a), (b, b > a), (c + 1, d > c), (d, d > c)) if there]
    high = [x + H for x, there in ((c, d > c), (d, d > c), (a, b > a), (b - 1, b > a)) if there]
    return [(0, min(low), max(low)), (1, min(high), max(high))]


def _asks(corners, long, rise):
    """What a layer needs on its left, from the end of the side that it is laid along, and on its right: the other sides
    are upright, or at 45 degrees."""
    zero = 0 * rise
    left, right = [(line * rise if long else zero) - a for line, a, _b in corners], [b + line * rise for line, _a, b in corners]
    return max(left, key=float), max(right, key=float)


@cache
def _layers(piece, long, most):
    """[(height, [(number of pieces, length of the side that it needs, what the layer holds)])]."""
    out, layer = [], {}
    if piece == "triangle":
        for m in range(1, most + 1):
            layer[m] = min(((float(sum(_asks(_corners(piece, what), long, RISE))), what) for what in (_row(m), _row(m, False))), key=lambda w: w[0])
        return [(1, [(m, *w) for m, w in layer.items()])]
    for h in HEIGHTS[piece]:
        layer, length, m = {}, h + 1, 0
        while m < most:
            # The pieces lie on the squares of a grid that begins in the corner. A row of no length is closed.
            spans = tuple((line + 1, length - line - 1) if long else (0, length - line - 1) for line in range(h))
            if all(b > a for a, b in spans):
                n = _band(piece, spans)
                for k in range(m + 1, min(n, most) + 1):
                    layer[k] = length, spans
                m = max(m, n)
            length += 1
        out.append((h, [(m, *w) for m, w in layer.items()]))
    return out


def _in_tan(piece, n_max):
    """[(size, layer, the number of pieces under it)]; a layer is (long, height, what it holds)."""
    rise, area = (RISE, RISE / 2) if piece == "triangle" else (1., len(_cells(piece)[0]))
    most = int(4 * math.sqrt(2 * n_max * area) / min(area, 1)) + 8
    ways = [(long, h, h * rise * (ROOT2 if long else 1), [(m, length / (ROOT2 if long else 1), what) for m, length, what in layer])
            for long in (False, True) for h, layer in _layers(piece, long, most)]
    best = [(0., None, 0)]
    for n in range(1, n_max + 1):
        least = math.inf, None, 0
        for long, h, thick, layer in ways:
            for m, length, what in layer:
                if length >= least[0] - EPS:
                    break
                size = max(length, best[n - m][0] + thick) if m < n else length
                if size < least[0] - EPS:
                    least = size, (long, h, what), max(0, n - m)
                if m >= n:
                    break
        best.append(least)
    return [_stack(best, n) for n in range(n_max + 1)]


def _stack(best, n):
    """(size, layers): the last one of them may have more pieces than what is left."""
    size, layers = best[n][0], []
    while n:
        _size, layer, n = best[n]
        layers.append(layer)
    return size, layers


def _write_tan(piece, n, found):
    _size, layers = found
    slanted = any(long for long, _h, _what in layers)
    field = FIELDS["Q(sqrt2,sqrt3)" if slanted and piece == "triangle" else "Q(sqrt2)" if slanted else "Q(sqrt3)" if piece == "triangle" else "Q"]
    rise, root = field.sqrt(field(3)) / 2 if piece == "triangle" else field(1), field.sqrt(field(2)) if slanted else field(0)
    placed, low, off, size = [], field(0), field(0), field(0)  # the lowest side, and how much smaller the tan is
    for long, h, what in layers:
        left, right = _asks(_corners(piece, what), long, rise)
        size = max(size, off + (left + right) * (root / 2 if long else 1), key=float)
        placed.append((long, what, low, off, left, right))
        if long:
            off = off + root * rise * h
        else:
            low, off = low + rise * h, off + rise * h
    parts = defaultdict(list)
    for long, what, low, off, left, right in placed:
        pieces = _pieces(piece, what if piece == "triangle" else (None, what), rise)[:n]
        n -= len(pieces)
        slide = (left + (size - off) * root - right) / 2 if long else left  # in the middle of the long side
        for u, v, k, count, step in _runs(pieces):
            u, v = slide + u, field(0) + v
            x, y = (size - off - (u + v) * root / 2, low + (u - v) * root / 2) if long else (u, low + v)
            parts[_key(LONG) if long else ()].append([text(x), text(y), _quarter(piece, k + long), count, step])
    return _packing(field, size, parts)


# ----------------------------------------------------------------------------
# triangles in rectangles


class _Cut:
    """The most triangles in a container of this size. A rectangle is (a, i, b, j): a * size - i * RISE wide and
    b * size - j * RISE high; a corner is (p, i, q, j) in the same way, from the middle or the corner of the container."""

    def __init__(self, container, size):
        self.container, self.size, self.known = container, size, {}

    def _long(self, a, i):
        return a * self.size - i * RISE

    def _fits(self, a, i):
        """The number of triangles in a row of this length."""
        return max(0, math.floor(2 * self._long(a, i) - 1 + EPS))

    def rectangle(self, a, i, b, j):
        """(number of triangles, does the first row go up?)."""
        key = a, i, b, j
        if key not in self.known:
            across = up = 0
            wide, high = self._long(a, i), self._long(b, j)
            if high >= RISE - EPS and wide >= 1 - EPS:
                across = self._fits(a, i) + self.rectangle(a, i, b, j + 1)[0]
            if wide >= RISE - EPS and high >= 1 - EPS:
                up = self._fits(b, j) + self.rectangle(a, i + 1, b, j)[0]
            self.known[key] = max(across, up), up > across
        return self.known[key]

    def cuts(self):
        """The ways to cut the container: (rows across it first, [(corner, rectangle)]). A row is (up, corner, length)."""
        name, s = self.container, self.size
        if name in ("square", "domino"):
            yield [], [((0, 0, 0, 0), (2 if name == "domino" else 1, 0, 1, 0))]
        elif name == "l-tromino":  # i rows on the lowest side and j on the left one, each one as long as it can be
            for i in range(int(s / RISE + EPS) + 1):
                for j in range(int(s / RISE + EPS) + 1):
                    for first in (True, False) if i and j else (True,):  # which ones have the corner
                        rows = [(False, (0, 0 if first else -j, 0, -k), (2, 0 if first else j)) for k in range(i)]
                        rows += [(True, (0, -k, 0, -i if first else 0), (2, i if first else 0)) for k in range(j)]
                        yield rows, [((0, -j, 0, -i), (2, j, 1, i)), ((0, -j, 1, 0), (1, j, 1, 0))]
                        yield rows, [((0, -j, 0, -i), (1, j, 2, i)), ((1, 0, 0, -i), (1, 0, 1, i))]
        else:  # i rows across the bar, on its highest side; the rest of the T has its middle down to its foot
            for i in range(int(s / RISE + EPS) + 1):
                rows = [(False, (-3 * H, 0, H, k + 1), (3, 0)) for k in range(i)]
                head = [((-H, 0, H, 0), (1, 0, 1, 0))] if name == "x-pentomino" else []
                yield rows, head + [((-3 * H, 0, -H, 0), (3, 0, 1, i)), ((-H, 0, -3 * H, 0), (1, 0, 1, 0))]
                yield rows, head + [((-H, 0, -3 * H, 0), (1, 0, 2, i)), ((-3 * H, 0, -H, 0), (1, 0, 1, i)), ((H, 0, -H, 0), (1, 0, 1, i))]

    def best(self):
        """(number of triangles, rows, rectangles)."""
        return max(((sum(self._fits(*length) for _up, _corner, length in rows) + sum(self.rectangle(*r)[0] for _corner, r in some), rows, some)
                    for rows, some in self.cuts()), key=lambda found: found[0])

    def rows(self):
        """[(up, corner, number of triangles)] of the best one."""
        _n, rows, some = self.best()
        out = [(up, corner, self._fits(*length)) for up, corner, length in rows]
        for (p, i0, q, j0), (a, i, b, j) in some:
            while (found := self.rectangle(a, i, b, j))[0]:
                if found[1]:
                    out.append((True, (p, i0, q, j0), self._fits(b, j)))
                    i, i0 = i + 1, i0 - 1
                else:
                    out.append((False, (p, i0, q, j0), self._fits(a, i)))
                    j, j0 = j + 1, j0 - 1
        return out


def _in_rectangles(container, n_max):
    """[(size, how it is written, container)]: a size is where a side has room for one more triangle, or one more row."""
    lengths = {"square": (1,), "domino": (1, 2), "l-tromino": (1, 2), "t-tetromino": (1, 2, 3), "x-pentomino": (1, 2, 3)}[container]
    top = 1.3 * math.sqrt(n_max * RISE / 2 / {"square": 1, "domino": 2, "l-tromino": 3, "t-tetromino": 4, "x-pentomino": 5}[container]) + 2
    sizes = {}
    for a in lengths:
        for j in range(int(a * top / RISE) + 1):
            for q in range(int(2 * (a * top - j * RISE)) + 1):
                sizes.setdefault(round((q / 2 + j * RISE) / a, 9), (q, j, a))
    order, counts = sorted(sizes)[1:], {}

    def count(k):
        if k not in counts:
            q, j, a = sizes[order[k]]
            counts[k] = _Cut(container, (q / 2 + j * RISE) / a).best()[0]
        return counts[k]

    out, low = [(0., None)], 0
    for n in range(1, n_max + 1):
        high, step = low, 1
        while count(high) < n:  # it is near the one before
            low, high, step = high + 1, min(high + step, len(order) - 1), 2 * step
        while low < high:
            middle = (low + high) // 2
            low, high = (low, middle) if count(middle) >= n else (middle + 1, high)
        q, j, a = sizes[order[low]]
        out.append(((q / 2 + j * RISE) / a, (q, j, a)))
    return out


def _write_rectangles(container, n, found):
    size, (q, j, a) = found
    field = FIELDS["Q(sqrt3)"]
    rise = field.sqrt(field(3)) / 2
    exact = (field(F(q, 2)) + rise * j) / a
    parts = defaultdict(list)
    for up, (p, i0, q0, j0), m in _Cut(container, size).rows():
        x0, y0 = exact * p - rise * i0, exact * q0 - rise * j0
        pieces = _pieces("triangle", _row(m), rise)[:n]
        n -= len(pieces)
        for u, v, k, count, step in _runs(pieces):
            x, y = (x0 + rise - v, y0 + u) if up else (x0 + u, y0 + v)
            parts[_key(UP) if up else ()].append([text(x), text(y), _quarter("triangle", k + up), count, step])
    return _packing(field, exact, parts)
