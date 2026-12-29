"""The obvious packings in rows: straight rows of pieces, one on the other, from one side of the container
to the other. For pieces made of unit squares, and for triangles, in a convex container.
In a half or a quarter of a circle, the first row lies on a straight side.

A row can always slide until it is where it has the most room, so a packing is only the place of the first
row, and what each row holds. In a band of two to four rows, the L's and the T's enter each other: the most
that a band can hold is found column by column.

A packing found in floating point gives the two rows, or the row, that hold the container open. Its size is
computed again from them, exactly when it needs nothing but square roots of 2 and 3, and its certificate is
checked like any other.
"""

from __future__ import annotations

import math
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, floor

from .fillings import _cells, _turned
from .numbers import FIELDS, NotInFieldError
from .shapes import Disc, Sector, container_shape
from .verify import rotation

EPS = 1e-9
RISE = math.sqrt(3) / 2  # of a row of triangles
HEIGHTS = {"square": (1,), "domino": (1, 2, 3), "l-tromino": (2, 3), "t-tetromino": (2, 3, 4), "triangle": (1,)}
# How the rows lie, as the quarter and the turn of their direction: along the sides of the container, up to its symmetries.
FRAMES = {"square": [(0, None)], "octagon": [(0, None)], "circle": [(0, None)], "tan": [(0, None), (1, "sqrt(2)-1")], "quarter-circle": [(0, None)]}
STARTS, PLACES = 8, 101  # of the first row: a few for all the numbers of pieces at once, then many for each one


# ----------------------------------------------------------------------------
# what a band can hold


@cache
def _moves(piece, h):
    """The ways to start pieces in one column of a band of h rows: (their cells, as bits, column by column, their orientations and rows)."""
    one = []
    for k, (shape, *_rest) in enumerate(_turned(piece)):
        for low in range(h - max(y for _x, y in shape)):
            one.append((sum(1 << (x * h + y + low) for x, y in shape), (k, low)))
    out = [(0, ())]
    for cells, place in one:
        out += [(cells | some, (*places, place)) for some, places in out if not cells & some]
    return sorted(out, key=lambda m: -len(m[1]))


def _column(piece, states, wall):
    """What fills one more column: ({cells taken in the next columns: most pieces so far}, {the same: (from which state, places)})."""
    h, least = len(wall[0]), max(states.values()) - 2  # what lags behind by more is left out
    shut = sum(1 << (j * h + y) for j, column in enumerate(wall) for y, closed in enumerate(column) if closed)
    after, back = {}, {}
    for state, n in states.items():
        if n < least:
            continue
        taken = state | shut
        for cells, places in _moves(piece, h):
            if not cells & taken:
                key, m = (state | cells) >> h, n + len(places)
                if after.get(key, -1) < m:
                    after[key], back[key] = m, (state, places)
    return after, back


@cache
def _width(piece):
    return 1 + max(x for shape, *_rest in _turned(piece) for x, _y in shape)


@cache
def _begun(piece, starts, columns):
    """The states after so many columns, when the rows have begun at starts[row] (None for a closed row) and go on."""
    if not columns:
        return {0: 0}
    wall = [[a is None or x < a for a in starts] for x in range(columns - 1, columns - 1 + _width(piece))]
    return _column(piece, _begun(piece, starts, columns - 1), wall)[0]


@cache
def _band(piece, spans, where=False):
    """The most pieces in rows that cover the columns spans[row] = (first, last + 1), from column 0; with where,
    [(column, row, orientation)]."""
    end, more = max(b for _a, b in spans), _width(piece)
    done = 0 if where else max(0, min(b for a, b in spans if b > a) - more + 1)
    states, steps = _begun(piece, tuple(a if b > a else None for a, b in spans), done), []
    for i in range(done, end):
        states, back = _column(piece, states, [[not a <= x < b for a, b in spans] for x in range(i, i + more)])
        steps.append(back)
    best = max(states.values())
    if not where:
        return best
    state, found = next(s for s, n in states.items() if n == best), []
    for i in range(end - 1, -1, -1):
        state, places = steps[i][state]
        found += [(i, low, k) for k, low in places]
    return found[::-1]


def _strip(low, high):
    """The most triangles, one up and one down in turn, between two lines that offer the segments low and high; with their
    corners: (number, first corner, [first, last + 1 pieces up], [the same down])."""
    best = 0, 0.0, (0, 0), (0, 0)
    for x in (low[0], low[1], high[0] - .5, high[1] - .5):
        f = x - math.floor(x)
        a, b = math.ceil(low[0] - f - EPS), math.floor(low[1] - f + EPS)
        c, d = math.ceil(high[0] - f - .5 - EPS), math.floor(high[1] - f - .5 + EPS)
        up, down = (max(a, c), min(b, d + 1)), (max(c, a - 1), min(d, b))
        n = max(0, up[1] - up[0]) + max(0, down[1] - down[0])
        if n > best[0]:
            best = n, f, up, down
    return best


# ----------------------------------------------------------------------------
# a convex container


class Rows:
    """Packings in rows for one direction of the rows."""

    def __init__(self, piece, container, frame):
        self.piece, self.container, self.frame = piece, container, frame
        self.rise = RISE if piece == "triangle" else 1.0
        self.area = RISE / 2 if piece == "triangle" else len(_cells(piece)[0])
        self.field, self.exact = _field(piece, container, frame)
        hull, notches = container_shape(container, 1, self.field)
        if notches:
            raise ValueError("the %s is not convex" % container)
        self.round = isinstance(hull, Disc)
        # Seen along the rows, does a half or a quarter of a circle have a straight side below, and one on the left?
        corner = isinstance(hull, Sector) and container == "quarter-circle"
        self.floor, self.wall = (corner or isinstance(hull, Sector) and not frame[0], corner or isinstance(hull, Sector) and bool(frame[0]))
        self.even = self.round and not self.wall  # is its left the mirror image of its right?
        if self.round:
            return
        c, s = self._turn()
        hull = [(c * x + s * y, c * y - s * x) for x, y in hull]
        self.low = min(y for _x, y in hull)
        self.sides, self.top = ([], []), max(y for _x, y in hull) - self.low
        for (ax, ay), (bx, by) in zip(hull, hull[1:] + hull[:1]):
            if ay != by:  # x = slope * y + place * size, on the left when the side goes down
                slope = (bx - ax) / (by - ay)
                self.sides[ay < by].append((slope, ax - slope * ay))
        self.walls = [[(float(m), float(p)) for m, p in side] for side in self.sides]
        left, right = ({(round(m, 9), round(p, 9)) for m, p in side} for side in ([(-m, -p) for m, p in self.walls[0]], self.walls[1]))
        self.even = left == right

    def _turn(self):
        quarter, turn = self.frame
        return rotation(quarter, self.field(0) if turn is None else self.field.sqrt(self.field(2)) - 1)

    def _chords(self, size, start):
        """What the container offers on the lines between the rows: from side to side."""
        if self.round:
            first = 0 if self.floor else math.ceil((-size - start) / self.rise - EPS)
            ys = [start + self.rise * i for i in range(first, first + int(2 * size / self.rise) + 2)]
            return first, [(0. if self.wall else -w, w) for w in (math.sqrt(max(0., size * size - y * y)) for y in ys if y <= size + EPS)]
        low, top = float(self.low) * size, float(self.top) * size
        ys = [low + start + self.rise * i for i in range(int((top - start) / self.rise + EPS) + 1)]
        left, right = self.walls
        return 0, [(max(m * y + p * size for m, p in left), min(m * y + p * size for m, p in right)) for y in ys]

    def _best(self, room, least):
        """(number, spans) of a band whose rows have these segments, when it holds more than least pieces; (0, None) otherwise."""
        if len(room) == 1:
            (a, b), = room
            return max(0, math.floor((b - a + EPS) / (1 if self.piece == "square" else 2))), None
        if sum([b - a for a, b in room if b > a]) + EPS < self.area * (least + 1):
            return 0, None
        ends = [a for a, b in room if b - a > 1 - EPS]
        if not self.even:  # a band and its mirror image hold as many
            ends += [b for a, b in room if b - a > 1 - EPS]
        best, seen = (0, None), set()
        for x in ends:  # the pieces against this end
            spans, cells, shift = [], 0, math.inf
            for a, b in room:
                a, b = ceil(a - x - EPS), floor(b - x + EPS)
                if b > a:
                    cells += b - a
                    if a < shift:
                        shift = a
                spans.append((a, b))
            if cells < self.area * (max(least, best[0]) + 1):
                continue
            key = tuple([(a - shift, b - shift) if b > a else (0, 0) for a, b in spans])
            if key not in seen:
                seen.add(key)
                n = _band(self.piece, key)
                if n > best[0]:
                    best = n, key
        return best

    def fill(self, size, start):
        """(number of pieces, [(first line, height, what the band holds)]) of the rows in the container of this size."""
        first, chords = self._chords(size, start)
        if self.piece == "triangle":
            bands = [(first + i, 1, _strip(*pair)) for i, pair in enumerate(zip(chords, chords[1:]))]
            return sum(b[2][0] for b in bands), [b for b in bands if b[2][0]]
        room = [(max(a, c), min(b, d)) for (a, b), (c, d) in zip(chords, chords[1:])]
        total, came = [0], []
        for i in range(1, len(room) + 1):
            best = total[-1], None
            for h in HEIGHTS[self.piece]:
                if h <= i:
                    n, spans = self._best(room[i - h:i], best[0] - total[i - h])
                    if n and total[i - h] + n > best[0]:
                        best = total[i - h] + n, (h, n, spans)
            total.append(best[0])
            came.append(best[1])
        bands, i = [], len(room)
        while i:
            if came[i - 1] is None:
                i -= 1
                continue
            h, *what = came[i - 1]
            i -= h
            bands.append((first + i, h, what))
        return total[-1], bands[::-1]

    def corners(self, band):
        """[(line, left, right)]: the ends of what a band holds, on the lines between its rows, up to its slide."""
        i, h, what = band
        if self.piece == "triangle":
            _n, _x, (a, b), (c, d) = what
            low = [x for x, there in ((a, b > a), (b, b > a), (c + 1, d > c), (d, d > c)) if there]
            high = [x + .5 for x, there in ((c, d > c), (d, d > c), (a, b > a), (b - 1, b > a)) if there]
            return [(i, min(low), max(low)), (i + 1, min(high), max(high))]
        n, spans = what
        if spans is None:
            width = n * (2 if self.piece == "domino" else 1)
            return [(i, 0, width), (i + 1, 0, width)]
        return [(i + line, a, b) for line, a, b in _ends(self.piece, spans)]

    def limits(self, bands):
        """What stops the size: the corners of the bands in a circle. In a polygon, lines [(size when the rows start at 0,
        slope along their start, how)], one for two walls that face each other, and one for the top. Above a corner of the
        container, two walls leave room at any size, from some start on: (this start, None, how)."""
        held = [self.corners(band) for band in bands]
        if self.round:
            return held
        most = {}
        for band, corners in enumerate(held):
            left, right = ([max((sign * (m * self.rise * line - ends[side]), (band, side, w, j)) for j, (line, *ends) in enumerate(corners))
                            for w, (m, _p) in enumerate(self.walls[side])] for side, sign in enumerate((1, -1)))
            for a, b in product(left, right):
                key = a[1][2], b[1][2]
                if key not in most or a[0] + b[0] > most[key][0]:
                    most[key] = a[0] + b[0], (a[1], b[1])
        out, base = [], float(self.low)
        for (w, v), (c, how) in most.items():
            (m, p), (m2, p2) = self.walls[0][w], self.walls[1][v]
            wide, lean = (m2 - m) * base + p2 - p, m - m2  # of the lowest line, for the size 1; and how much it narrows
            if wide > EPS:
                out.append((c / wide, lean / wide, how))
            elif lean < -EPS:
                out.append((-c / lean, None, how))
        return [*out, (self.rise * max(line for line, _a, _b in held[-1]) / float(self.top), 1 / float(self.top), None)]

    def size(self, limits, start):
        """The least size for these limits, at this start."""
        if self.round:
            return math.sqrt(max(self.slide([(x, (start + self.rise * line) ** 2) for line, a, b in band for x in (a, b)])[0] for band in limits))
        return max(p + q * start for p, q, _how in limits if q is not None)

    def tighten(self, limits):
        """(size, start, the two limits that meet there): the least size for these limits."""
        if self.floor:
            return self.size(limits, 0.), 0., None
        if self.round:
            a, b, ratio = -1., 1., (math.sqrt(5) - 1) / 2
            c, d = b - ratio * (b - a), a + ratio * (b - a)
            low, high = self.size(limits, c), self.size(limits, d)
            while b - a > 1e-12:
                if low < high:
                    b, d, high = d, c, low
                    c = b - ratio * (b - a)
                    low = self.size(limits, c)
                else:
                    a, c, low = c, d, high
                    d = a + ratio * (b - a)
                    high = self.size(limits, d)
            return min((low, c), (high, d)) + (None,)
        start, _q, held = max((l for l in limits if l[1] is None), key=lambda l: l[0], default=(0., None, None))
        if start < EPS:
            start, held = 0., None
        limits = [l for l in limits if l[1] is not None]
        p, q, how = max(limits, key=lambda l: (l[0] + l[1] * start, l[1]))
        while q < -EPS:  # down along the limit, to the first one that goes up
            t, _slope, line = min(((max(start, (l[0] - p) / (q - l[1])), -l[1], l) for l in limits if l[1] > q + EPS), key=lambda c: c[:2])
            start, held, (p, q, how) = t, how, line
        return p + q * start, start, (how, held)


    def slide(self, points):
        """What _slide gives, or the place against the wall."""
        if not self.wall:
            return _slide(points)
        slide = -min(x for x, _y2 in points)
        return max((x + slide) ** 2 + y2 for x, y2 in points), slide


@cache
def _ends(piece, spans):
    """[(line, left, right)] of the fullest band, on the lines between its rows."""
    cells = defaultdict(list)
    for x, y, k in _band(piece, spans, True):
        for a, b in _turned(piece)[k][0]:
            cells[y + b].append(x + a)
    return [(y + e, min(row), max(row) + 1) for y, row in sorted(cells.items()) for e in (0, 1)]


def _slide(points):
    """(the least square of a radius, slide): points (x, square of y) of a band that slides along x, in a circle on the axis."""
    # The square of the distance is slide² + a line for each point: at the best slide, one of them is at its lowest, or two meet.
    lines = [(2 * x, x * x + y2) for x, y2 in points]
    down = up = None  # the last ones seen that go down, and up, where they are the greatest
    slide = -(min(x for x, _y in points) + max(x for x, _y in points)) / 2
    for _ in range(len(lines) + 2):
        m, c = max(lines, key=lambda l: l[0] * slide + l[1])
        if (m, c) in (down, up) or 2 * slide + m == 0:
            break
        if 2 * slide + m > 0:
            up, other = (m, c), down
        else:
            down, other = (m, c), up
        lowest = -m / 2
        slide = lowest if other is None else min(max((other[1] - c) / (m - other[0]), min(lowest, slide)), max(lowest, slide))
    return slide * slide + max(m * slide + c for m, c in lines), slide


def _field(piece, container, frame):
    """(the field of the coordinates, are they short enough to be written there?)."""
    needs = {"triangle": 3, "hexagon": 3, "octagon": 2, "pentagon": 5, "heptagon": 7}
    roots = {needs[s] for s in (piece, container) if s in needs} | ({2} if frame[1] else set())
    names = {2: "sqrt2", 3: "sqrt3", 5: "sin72", 7: "sin(pi/7)"}
    return FIELDS["Q(%s)" % ",".join(names[r] for r in sorted(roots)) if roots else "Q"], not roots & {5, 7}


def knows(piece, container):
    return piece in HEIGHTS and container not in ("l-tromino", "t-tetromino", "x-pentomino")


def frames(container):
    return FRAMES.get(container, [(0, None), (1, None)])


def descend(piece, container, n_max, frame, k):
    """[(size, frame, start)], with n as the index: the least sizes for 1 to n_max pieces with the rows in this direction,
    when the first one starts at k of the STARTS places."""
    rows, best = Rows(piece, container, frame), [(math.inf, frame, 0.)] * (n_max + 1)
    if rows.floor and k:  # its first row has one place only
        return best
    size, start = 2., rows.rise * k / STARTS
    while rows.fill(size, start)[0] < n_max:
        size *= 1.1
    while True:
        n, bands = rows.fill(size, start)
        if not n:
            return best
        limits = rows.limits(bands)
        size = rows.size(limits, start)
        least = (size, frame, start) if rows.round else (lambda s, x, _held: (s, frame, x))(*rows.tighten(limits))
        for m in range(min(n, n_max), 0, -1):
            if best[m][0] <= least[0]:
                break
            best[m] = least
        size *= 1 - 1e-7


def least(found):
    """The best of several of them."""
    return [min(ways, key=lambda w: w[0]) for ways in zip(*found)]


def settle(piece, container, found):
    """The packings of 1 to n_max pieces that descend found, with n as the index: (size, frame, start, bands, held). The first
    row is at its best place, and a packing of more pieces takes the place of a larger one."""
    return _grown([None] + [_tight(piece, container, n, *found[n]) for n in range(1, len(found))])


def finer(piece, container, sizes, frame, k):
    """{n: packing}: what is smaller than these sizes when the first row starts at k of the PLACES, in this direction."""
    rows, out, n = _rows(piece, container, frame), {}, len(sizes) - 1
    if rows.floor:
        return out
    start = rows.rise * k / PLACES
    while n > 0:
        size = sizes[n] * (1 - 1e-7)
        m = rows.fill(size, start)[0]
        if m >= n:
            out[n], m = _tight(piece, container, n, size, frame, start), n - 1
        n = m  # a smaller container has no more pieces than this one: nothing to see between the two
    return out


def finish(found, smaller):
    """The packings that settle found, or what is smaller in what finer found."""
    return _grown([None] + [min([found[n], *(some[n] for some in smaller if n in some)], key=lambda p: p[0]) for n in range(1, len(found))])


def _grown(found):
    for n in range(len(found) - 2, 0, -1):
        if found[n + 1][0] <= found[n][0]:
            found[n] = found[n + 1]
    return found


def search(piece, container, n_max):
    """All of it: the packings of 1 to n_max pieces, as settle gives them."""
    ways = frames(container)
    found = settle(piece, container, least(descend(piece, container, n_max, frame, k) for frame in ways for k in range(STARTS)))
    sizes = [0] + [size for size, *_how in found[1:]]
    return finish(found, [finer(piece, container, sizes, frame, k) for frame in ways for k in range(PLACES)])


def _tight(piece, container, n, size, frame, start):
    """The packing at this start, once its first row is at its best place; None if it has less than n pieces."""
    rows, out = _rows(piece, container, frame), None
    m, bands = rows.fill(size * (1 + 1e-8), start)
    while m >= n:
        size, start, held = rows.tighten(rows.limits(bands))
        if out and size >= out[0]:
            break
        out = size, frame, start, bands, held
        m, bands = rows.fill(size * (1 - 1e-7), start)
    return out


# ----------------------------------------------------------------------------
# writing a packing: the exact size, then the coordinates


Q, Q3 = FIELDS["Q"], FIELDS["Q(sqrt3)"]
SHORT = 10 ** 12  # the decimals of what is not written with square roots


@cache
def _basis(field):
    """[(root, the row that reads its coefficient)] of a field made of square roots of whole numbers."""
    roots = [r for r in (1, 2, 3, 6) if _has(field, r)]
    size = field.degree
    rows = [[field.sqrt(field(r)).c[k] for r in roots] + [F(int(i == k)) for i in range(size)] for k in range(size)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        rows = [row if j == i else [x - row[i] * y for x, y in zip(row, rows[i])] for j, row in enumerate(rows)]
    return [(r, rows[i][size:]) for i, r in enumerate(roots)]


def _has(field, r):
    try:
        return bool(field.sqrt(field(r)))
    except NotInFieldError:
        return False


def text(x):
    """A number of such a field, as FORMAT.md § 2 writes it."""
    out = ""
    for root, reads in _basis(x.field):
        q = sum((a * b for a, b in zip(reads, x.c)), F(0))
        if not q:
            continue
        top, low = abs(q.numerator), q.denominator
        if low > 10 ** 4 and SHORT % low == 0:
            whole, rest = divmod(top * (SHORT // low), SHORT)
            word = ("%d.%012d" % (whole, rest)).rstrip("0")
        else:
            word = "%d" % top if root == 1 else ("" if top == 1 else "%d*" % top) + "sqrt(%d)" % root
            word += "" if low == 1 else "/%d" % low
        if root != 1 and "." in word:
            word += "*sqrt(%d)" % root
        out += ("-" if q < 0 else "+" if out else "") + word
    return out or "0"


def _simple(low, high):
    """The simplest number in the middle of an interval."""
    middle, reach = (low + high) / 2, (high - low) / 4
    for d in (1, 2, 4, 10, 100, 1000, 10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10, SHORT):
        x = F(round(middle * d), d)
        if abs(x - F(middle)) <= F(reach) or d == SHORT:
            return x


def _up(x):
    return F(math.ceil(x * SHORT) + 20, SHORT)


@cache
def _rows(piece, container, frame):
    return Rows(piece, container, frame)


def written(piece, container, n, packing):
    """n pieces of a packing that search gives, as rows.py reads it."""
    _size, frame, start, bands, held = packing
    rows = _rows(piece, container, frame)
    field = rows.field if rows.exact and not rows.round else Q3 if rows.piece == "triangle" else Q
    rise = field.sqrt(field(3)) / 2 if rows.piece == "triangle" else field(1)
    limits, corners = rows.limits(bands), [rows.corners(b) for b in bands]
    if rows.round:
        side, first, slides = _in_circle(rows, corners, start, field)
    elif rows.exact:
        side, first, slides = _in_polygon(rows, corners, held, field, rise)
    else:
        side, first, slides = _in_decimals(rows, corners, limits, start, field)
    quarter, turn = rows.frame
    c, s = rotation(quarter, field(0) if turn is None else field.sqrt(field(2)) - 1)
    out = []
    for (i, _h, what), slide in zip(bands, slides):
        pieces = _pieces(rows.piece, what, rise)[:n]
        n -= len(pieces)
        for u, v, k, count, step in _runs(pieces):
            x, y = slide + u, first + rise * i + v
            out.append([text(c * x - s * y), text(s * x + c * y), _quarter(rows.piece, k + quarter), count, step])
    side = side if isinstance(side, str) else text(side)
    return {"side": side, **({} if rows.field.name == "Q" else {"field": rows.field.name}), **({"along": [text(c), text(s)]} if quarter or turn else {}),
            **({"turn": turn} if turn else {}), "rows": out}


def _quarter(piece, k):
    """The same look, with the least quarter turns."""
    return k % {"square": 1, "x-pentomino": 1, "domino": 2}.get(piece, 4)


def _runs(pieces):
    """[(x, y, quarter, count, step)]: the pieces of a band, those that follow each other at the same step together."""
    groups, out = defaultdict(list), []
    for x, y, k in pieces:
        groups[float(y), k].append((x, y))
    for (_y, k), places in groups.items():
        left = {x: y for x, y in places}
        while left:
            x = min(left)
            count, step = max((_count(left, x, int(z - x)), -int(z - x)) for z in left if z > x and (z - x).denominator == 1) if len(left) > 1 else (1, -1)
            out.append((x, left[x], k, count, -step))
            for i in range(count):
                del left[x - i * step]
    return out


def _count(places, x, step):
    n = 1
    while x + n * step in places:
        n += 1
    return n


def _pieces(piece, what, rise):
    """[(x, y, quarter)] of what a band holds, from its slide and its first line."""
    if piece == "triangle":
        _n, _x, up, down = what
        return sorted([(k + F(1, 2), rise / 3, 1) for k in range(*up)] + [(F(k + 1), rise * 2 / 3, 3) for k in range(*down)], key=lambda p: p[0])
    n, spans = what
    if spans is None:
        width = 2 if piece == "domino" else 1
        return [(F(width * (2 * k + 1), 2), F(1, 2), 0) for k in range(n)]
    out = []
    for x, y, k in _band(piece, spans, True):
        _shape, u, v, own = _turned(piece)[k]
        out.append((x + u, y + v, own))
    return out


def _in_polygon(rows, corners, held, field, rise):
    """Exactly: the size and the start where the one or two limits meet, then the slides."""
    low, top = rows.low, rows.top

    def bound(band, side, w, j):
        slope, place = rows.sides[side][w]
        line, *ends = corners[band][j]
        end = field(F(ends[side]))
        sign = 1 if side == 0 else -1
        return sign * (slope * low + place), sign * slope, sign * (slope * rise * line - end)

    # The size and the start are where two lines a * size + b * start + c = 0 meet. Each one is a limit between
    # two walls, or how = None: the top for what stops the size, and the lowest start for the other one.
    how, other = held
    a, b, c = [x + y for x, y in zip(*(bound(*one) for one in how))] if how else (top, field(-1), field(-rise * max(l for l, _x, _y in corners[-1])))
    a2, b2, c2 = [x + y for x, y in zip(*(bound(*one) for one in other))] if other else (field(0), field(1), field(0))
    size, start = (b * c2 - b2 * c) / (a * b2 - a2 * b), (a2 * c - a * c2) / (a * b2 - a2 * b)
    slides = []
    for i, band in enumerate(corners):
        ends = []
        for side in (0, 1):
            reach = [x * size + y * start + z for w in range(len(rows.sides[side])) for x, y, z in (bound(i, side, w, j) for j in range(len(band)))]
            ends.append(max(reach, key=float))
        low_, high = float(ends[0]), -float(ends[1])
        slides.append(ends[0] if high - low_ < 1e-6 else field(_simple(low_, high)))
    return size, low * size + start, slides


def _in_decimals(rows, corners, limits, start, field):
    """With decimals, a little above what is needed."""
    size = _up(rows.size(limits, start))
    first = _simple(float(rows.low) * float(size) + start, float(rows.low) * float(size) + start + 1e-11)
    slides = []
    for band in corners:
        ys = [(float(first) + rows.rise * line, a, b) for line, a, b in band]
        left = max(m * y + p * float(size) - a for y, a, _b in ys for m, p in rows.walls[0])
        right = min(m * y + p * float(size) - b for y, _a, b in ys for m, p in rows.walls[1])
        slides.append(field(_simple(left, right) if right - left > 1e-6 else F(round((left + right) / 2 * SHORT), SHORT)))
    return field(size), field(first), slides


def _in_circle(rows, corners, start, field):
    """The square of the size is a fraction when each row has its middle on the axis; decimals otherwise."""
    spread = [{(a, b) for _line, a, b in band} for band in corners]
    if rows.rise == 1 and all(len(s) == 1 for s in spread) and not (rows.floor or rows.wall):
        reach = [(F(b - a) ** 2 / 4 + F(line) ** 2, line) for band in corners for line, a, b in band]  # reach + 2 * line * start + start²
        value = [float(c + 2 * line * F(start)) for c, line in reach]
        held = [r for r, v in zip(reach, value) if v > max(value) - 1e-6]
        (c, line), (c2, line2) = min(held, key=lambda r: r[1]), max(held, key=lambda r: r[1])
        exact = (c2 - c) / (2 * (line - line2)) if line != line2 else -F(line)
        square = max(c + 2 * line * exact for c, line in reach) + exact * exact
        return _root(square), field(exact), [field(-F(a + b) / 2) for ((a, b),) in spread]
    found = []
    for near in (3e-8, 1e-12):  # a short number, if it is as good
        first = F(0) if rows.floor else _simple(start - near, start + near)
        slides = [_simple(x - 1e-12, x + 1e-12) for x in (rows.slide([(x, (float(first) + rows.rise * line) ** 2) for line, a, b in band for x in (a, b)])[1] for band in corners)]
        size = max(math.hypot(float(slide) + x, float(first) + rows.rise * line) for band, slide in zip(corners, slides) for line, a, b in band for x in (a, b))
        found.append((size, first, slides))
    size, first, slides = found[found[0][0] > found[1][0] + 1e-12]
    # When the rows are at a simple place, for triangles on a grid with the centre of the circle, the square of the size may be a fraction.
    root = field.sqrt(field(3)) if rows.rise != 1 else field(1)
    low, places = root * _simple(start / float(root) - 3e-8, start / float(root) + 3e-8), [_simple(float(x) - 3e-8, float(x) + 3e-8) for x in slides]
    rise = root / 2 if rows.rise != 1 else root
    square = max((r * r + h * h for r, h in ((slide + F(x), low + rise * line) for band, slide in zip(corners, places) for line, a, b in band for x in (a, b))), key=float)
    if square.rational() is not None and square.rational().denominator < 10 ** 6 and float(square) < (size + 1e-12) ** 2:
        return _root(square.rational()), low, [field(x) for x in places]
    return field(_up(size)), field(first), [field(x) for x in slides]


def _root(square):
    """The square root of a fraction, as an expression."""
    n, d = square.numerator * square.denominator, square.denominator
    out, k = 1, 2
    while k * k <= n:
        while n % (k * k) == 0:
            n, out = n // (k * k), out * k
        k += 1
    q = F(out, d)
    if n == 1:
        return text(Q(q))
    return ("" if q.numerator == 1 else "%d*" % q.numerator) + "sqrt(%d)" % n + ("" if q.denominator == 1 else "/%d" % q.denominator)
