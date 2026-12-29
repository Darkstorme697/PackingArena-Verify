"""The obvious packings cut out of a lattice: a container laid on the densest regular arrangement of a piece, one
row of it along a side. For the circle, its half and its quarter, the regular polygons, the tan and the X, in every container.
The tan has two: with all the long sides parallel, and with four of them around each tilted square. Between walls at
right angles, rows of both kinds go together (tan_rows.py).

Pentagons and heptagons lie head to tail, as in the densest double lattice (G. and W. Kuperberg, 1990). The L, the T
and the X are also cut into rectangles that have an arrangement each. Halves and quarters of a disc have such a double
lattice too, whose rows go up at 54 degrees; they also make whole discs, or stand in a box each.

Where the container lies on the arrangement is searched in floating point. For given pieces the least size is a
linear program with three unknowns, or the least circle around them: the sides that hold them give it again exactly
when it needs nothing but square roots of 2 and 3, and with decimals, a little above, otherwise. The packing is
checked like any other.
"""

from __future__ import annotations

import math
from decimal import ROUND_CEILING, Decimal, localcontext
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from typing import NamedTuple

from . import tan_rows, tilings
from .numbers import FIELDS
from .row_search import _quarter, _slide, text
from .shapes import container_shape, piece_parts
from .verify import rotation

EPS = 1e-9
PIECES = ("circle", "semicircle", "quarter-circle", "pentagon", "hexagon", "heptagon", "octagon", "tan", "x-pentomino")
# The containers that are not convex, as rectangles: (the convex container, where its corner lies, for the size 1).
CUTS = {
    "l-tromino": ((("domino", (0, 0)), ("square", (0, 1))),),
    "t-tetromino": ((("bar", (F(-3, 2), F(-1, 2))), ("square", (F(-1, 2), F(-3, 2)))),),
    "x-pentomino": ((("bar", (F(-3, 2), F(-1, 2))), ("square", (F(-1, 2), F(-3, 2))), ("square", (F(-1, 2), F(1, 2)))),),
}
SECTORS = {"semicircle": 2, "quarter-circle": 1}  # how many quarters of a disc
FLOORS = {"semicircle": ((0, 1),), "quarter-circle": ((0, 1), (1, 0))}  # as a container: its straight sides, by their inner normals
GRID = 16  # places of the container on the arrangement, each way
DIGITS = 40  # of the computations with decimals
SPREAD = Decimal("1.00000000000002")  # between pieces with rounded places


class Frame(NamedTuple):
    """An arrangement and how it lies: as many quarter turns, and 2 * atan(turn)."""

    lattice: str
    quarter: int
    turn: str | None


class Way(NamedTuple):
    """How n pieces are packed: where the origin of the arrangement lies, from the inner point of the container, or what
    tan_rows needs."""

    frame: Frame
    x: float | tuple
    y: float | None


# ----------------------------------------------------------------------------
# numbers: of a field, or decimals


def _decimal(x):
    if isinstance(x, (int, Decimal)):
        return Decimal(x)
    if isinstance(x, F):
        return Decimal(x.numerator) / Decimal(x.denominator)
    low, high = x.enclose(4 * DIGITS)
    return _decimal((low + high) / 2)


class Numbers:
    """The numbers that a packing is written with."""

    def __init__(self, piece, container, turned):
        needs = {"circle": 3, "triangle": 3, "hexagon": 3, "octagon": 2, "pentagon": 5, "heptagon": 7}
        roots = {needs[s] for s in (piece, container) if s in needs and (s != "circle" or s == piece and container not in SECTORS)} | ({2} if turned == "sqrt(2)-1" or (piece, container) == ("circle", "tan") or piece == "tan" and (container in CUTS or container in tan_rows.CONTAINERS) else set())
        names = {2: "sqrt2", 3: "sqrt3", 5: "sin72", 7: "sin(pi/7)"}
        self.optional = "octagon" not in (piece, container)  # is the field only for the packings with a root of 2 in their numbers?
        self.field = FIELDS["Q(%s)" % ",".join(names[r] for r in sorted(roots)) if roots else "Q"]
        # A circle around circles has its centre at an irrational point.
        self.exact = not roots & {5, 7} and turned in (None, "sqrt(2)-1") and (piece, container) != ("circle", "circle") and not {piece, container} & set(SECTORS)

    def __call__(self, x):
        """A number of the field, or a fraction."""
        return (x if hasattr(x, "field") else self.field(x)) if self.exact else _decimal(x)

    def sqrt(self, x):
        return self.field.sqrt(self.field(x)) if self.exact else _decimal(x).sqrt()

    def write(self, x, up=False):
        if self.exact:
            return text(x)
        digits = 12 if up else 15
        x = x.quantize(Decimal(1).scaleb(-digits), ROUND_CEILING if up else None)
        return "{:f}".format(x).rstrip("0").rstrip(".") if x else "0"


# ----------------------------------------------------------------------------
# arrangements


def _faces(arc, a, b):
    """Is the direction (a, b) one of this arc? arc: its two ends, or None for a whole circle."""
    return arc is None or arc[0][0] * b - arc[0][1] * a >= 0 and a * arc[1][1] - b * arc[1][0] >= 0


def _turned(points, c, s):
    return [(c * x - s * y, s * x + c * y) for x, y in points]


def _outline(piece, numbers):
    """The corners of the piece, counterclockwise: none for a circle."""
    if piece == "circle":
        return []
    if piece in SECTORS:
        return [(numbers(x), numbers(y)) for x, y in ((1, 0), (0, 1), (-1, 0))[:SECTORS[piece] + 1] + ((0, 0),) * (piece == "quarter-circle")]
    if piece == "x-pentomino":  # its hull
        h, t = F(1, 2), F(3, 2)
        corners = [(t, -h), (t, h), (h, t), (-h, t), (-t, h), (-t, -h), (-h, -t), (h, -t)]
    else:
        (corners,) = piece_parts(piece, numbers.field)
    return [(numbers(x), numbers(y)) for x, y in corners]


def _head_to_tail(corners):
    """The step along the axis of an odd polygon, the one across, and the place of the pieces that lie the other way."""
    length = max(x for x, _y in corners) - min(x for x, _y in corners)

    def ends(y):
        out = []
        for (ax, ay), (bx, by) in zip(corners, corners[1:] + corners[:1]):
            if min(ay, by) <= y <= max(ay, by) and ay != by:
                out.append(ax + (y - ay) * (bx - ax) / (by - ay))
        return min(out), max(out)

    heights = sorted({y for _x, y in corners if y > 0})
    low, wide = Decimal(0), length
    for high in heights:
        a, b = ends(high)
        if b - a <= length / 2:
            y = low + (high - low) * (wide - length / 2) / (wide - (b - a))
            return length, 4 * y, (2 * ends(y)[0], -2 * y)
        low, wide = high, b - a
    raise AssertionError("no chord of half the length")


def _sectors(piece, name, numbers):
    """The arrangements of halves or quarters of a disc: the least area for a double lattice, whole discs, or a box for each one."""
    one, zero = numbers(1), numbers(0)
    if name == "boxes":
        return (one * SECTORS[piece], zero), (zero, one), [(zero, zero, 0)]
    if name != "dense":
        whole = [(zero, zero, k) for k in range(0, 4, SECTORS[piece])]
        return (2 * one, zero), (one, numbers.sqrt(3)) if name == "discs" else (zero, 2 * one), whole
    root = numbers.sqrt(5)
    sine, cosine = numbers.sqrt(10 - 2 * root) / 4, (1 + root) / 4  # of 36 degrees
    if piece == "semicircle":  # each one touches the arc of two others, at 30 and at 126 degrees
        x, y = numbers.sqrt(3), one
        return ((root - 1) * sine, (root - 1) * cosine), (-2 * sine - x, 2 * cosine - y), [(zero, zero, 0), (x, y, 2)]
    # The straight side on the left is against the one of another, and the arc touches a third one at 54 degrees.
    return ((1 - root) * sine, (root - 1) * cosine), (-2 * sine, 1 - 2 * cosine), [(zero, zero, 0), (zero, one, 2)]


def _lattice(piece, name, numbers):
    """(first step, second step, [(x, y, quarter)]): the pieces of one cell."""
    one, zero = numbers(1), numbers(0)
    if piece in SECTORS:
        return _sectors(piece, name, numbers)
    if name == "square":
        side = {"circle": 2, "tan": 1}.get(piece) or 1 + numbers.sqrt(2)
        return (side * one, zero), (zero, side * one), [(zero, zero, 0)] + ([(zero, zero, 2)] if piece == "tan" else [])
    if name == "diamonds":  # their long sides are the sides of tilted squares
        return (one, one), (one, -one), [(zero, zero, 0), (zero, zero, 2), (one, zero, 1), (one, zero, 3)]
    if piece == "circle":
        return (2 * one, zero), (one, numbers.sqrt(3)), [(zero, zero, 0)]
    if piece == "hexagon":
        root = numbers.sqrt(3)
        return (zero, root), (3 * one / 2, root / 2), [(zero, zero, 0)]
    if piece == "octagon":
        root = numbers.sqrt(2)
        return (one + root, -root / 2), (-root / 2, one + root), [(zero, zero, 0)]
    if piece == "x-pentomino":
        return (2 * one, one), (-one, 2 * one), [(zero, zero, 0)]
    along, across, (x, y) = _head_to_tail(_outline(piece, numbers))
    return (along, zero), (zero, across), [(zero, zero, 0), (x, y, 2)]


@cache
def frames(piece, container):
    """The ways to lay the arrangements, up to the symmetries of the container and theirs."""
    slanted = "sqrt(2)-1"
    if piece in SECTORS:
        # A line of the arrangement is along a side of the container; between walls that are not alike, along each of them.
        walls = {"tan": (0, 45, 90), **dict.fromkeys(("domino", "bar", "l-tromino", "t-tetromino", "quarter-circle"), (0, 90))}.get(container, (0,))
        first, second, _cell = _lattice(piece, "dense", Numbers(piece, container, None))
        lines = sorted({0., *(math.degrees(math.atan2(i * first[1] + j * second[1], i * first[0] + j * second[0])) % 180 for i, j in ((1, 0), (0, 1), (1, 1), (1, -1)))})
        if container == "circle":
            return [Frame(name, 0, None) for name in ("dense", "discs", "square", "boxes")]
        return [Frame("dense", *_angle((wall - line) % 180)) for wall in walls for line in lines] + [
            Frame(name, *_angle(wall)) for name in ("discs", "square", "boxes") for wall in walls] + ([Frame("boxes", *_angle(45))] if 45 not in walls else [])
    if piece in ("pentagon", "heptagon"):
        k = 5 if piece == "pentagon" else 7
        base = [90 + F(180 * i, k) for i in range(k)] + [F(0)]
        if container in ("circle",):
            base = [F(0)]
        elif container == "tan":
            base += [a + 45 for a in base]
        elif container in ("domino", "bar"):
            base += [a + 90 for a in base]
        else:  # the mirror image is as good
            base = [a for a in base if a % 180 <= 90]
        return [Frame("dense", *_angle(a % 180)) for a in base]
    if container == "circle":
        return [Frame(name, 0, None) for name in {"tan": ("square", "diamonds"), "circle": ("dense", "square"), "octagon": ("dense", "square")}.get(piece, ("dense",))]
    if piece == "x-pentomino":
        rows = [(0, None), *(_angle(math.degrees(math.atan(t)) % 90) for t in (-F(1, 2), F(1, 3)))]
        if container == "tan":
            rows += [(0, slanted), *(_angle((math.degrees(math.atan(t)) + 45) % 90) for t in (-F(1, 2), F(1, 3)))]
        return [Frame("dense", *a) for a in rows]
    turns = [(q, t) for t in ((None, slanted) if container == "tan" or piece == "octagon" else (None,)) for q in (0, 1)]
    if piece == "tan":
        if container == "octagon":
            turns += [(0, slanted), (1, slanted)]
        # Between walls at right angles, the diamonds are only worth something when they are tilted.
        tilted = {"octagon": (None,), **dict.fromkeys(("triangle", "pentagon", "hexagon", "heptagon"), (None, slanted))}.get(container, (slanted,))
        return [Frame("square", *a) for a in turns] + [Frame("diamonds", 0, t) for t in tilted] + ([Frame("rows", 0, None)] if container in tan_rows.CONTAINERS else [])
    out = [Frame("dense", *a) for a in turns]
    if piece in ("circle", "octagon"):
        out += [Frame("square", q, t) for q, t in turns if q == 0]
    return out


def _angle(degrees):
    """(quarter, turn), with decimals: a turn that is rounded is a turn all the same."""
    quarter = round(float(degrees) / 90)
    rest = float(degrees) - 90 * quarter
    return quarter % 4, None if abs(rest) < 1e-12 else "%.17f" % math.tan(math.radians(rest) / 2)


# ----------------------------------------------------------------------------
# containers


def _hull(container, numbers):
    """(corners of the convex container of size 1, a point inside)."""
    if container == "bar":
        corners = [(0, 0), (3, 0), (3, 1), (0, 1)]
    else:
        corners, _notches = container_shape(container, 1, numbers.field)
    corners = [(numbers(x), numbers(y)) for x, y in corners]
    if container == "tan":  # its middle is on its long side
        return corners, (numbers(F(1, 4)), numbers(F(1, 4)))
    return corners, tuple(sum(p[i] for p in corners) / len(corners) for i in (0, 1))


# The inner corners of the containers that are not convex, seen from a point that sees everything: (outline, that point, [(corner, where the notch lies from it)]).
_NOTCHED = {
    "l-tromino": ([(0, 0), (2, 0), (2, 2), (0, 2)], (F(1, 2), F(1, 2)), [((1, 1), (1, 1))]),
    "t-tetromino": ([(F(-3, 2), F(-3, 2)), (F(3, 2), F(-3, 2)), (F(3, 2), F(1, 2)), (F(-3, 2), F(1, 2))], (0, F(0)),
                    [((F(x, 2), F(-1, 2)), (x, -1)) for x in (-1, 1)]),
    "x-pentomino": ([(F(-3, 2), F(-3, 2)), (F(3, 2), F(-3, 2)), (F(3, 2), F(3, 2)), (F(-3, 2), F(3, 2))], (0, 0),
              [((F(x, 2), F(y, 2)), (x, y)) for x in (-1, 1) for y in (-1, 1)]),
}


class Limit(NamedTuple):
    """a * x + b * y + (reach of the piece in this direction) <= size * room."""

    a: object
    b: object
    room: object
    reach: tuple  # for each piece of the cell


class Laid:
    """A piece, a container and a way to lay the arrangement."""

    def __init__(self, piece, container, frame):
        self.piece, self.container, self.frame = piece, container, frame
        self.numbers = numbers = Numbers(piece, container, frame.turn)
        self.round = container == "circle"
        with localcontext() as context:
            context.prec = DIGITS
            turn = numbers(0) if frame.turn is None else numbers.sqrt(2) - 1 if frame.turn == "sqrt(2)-1" else Decimal(frame.turn)
            self.turning = c, s = rotation(frame.quarter, turn)
            first, second, cell = _lattice(piece, frame.lattice, numbers)
            (self.first, self.second), places = _turned([first, second], c, s), _turned([p[:2] for p in cell], c, s)
            self.cell = [(x, y, k) for (x, y), (_x, _y, k) in zip(places, cell)]
            outline, turns = _outline(piece, numbers), ((c, s), (-s, c), (-c, -s), (s, -c))
            self.outlines = [_turned(outline, *turns[k]) for _x, _y, k in cell]
            # The arc of each piece of the cell: its two ends, in directions, or None for a whole circle. No arc: an empty list.
            self.arcs = [None] * len(cell) if piece == "circle" else [(some[0], some[SECTORS[piece]]) for some in self.outlines] if piece in SECTORS else []
            self.floors = [(numbers(a), numbers(b)) for a, b in FLOORS.get(container, ())]
            if self.floors:
                self.round = True
                self.under = [[-self._reach(-a, -b)[k] for a, b in self.floors] for k in range(len(cell))]  # where each piece begins, from its place
            if self.round:
                self.centre, self.limits, self.notches = (numbers(0), numbers(0)), [], []
            elif container in _NOTCHED:
                corners, centre, notches = _NOTCHED[container]
                corners, self.centre = [(numbers(x), numbers(y)) for x, y in corners], tuple(map(numbers, centre))
                self.limits = self._sides(corners)
                self.notches = []  # for each inner corner, the limits of which one is enough
                for corner, way in notches:
                    x, y = (numbers(p) - q for p, q in zip(corner, self.centre))
                    known = []
                    for a, b in self._normals(way):
                        known.append(len(self.limits))
                        self.limits.append(Limit(a, b, a * x + b * y, self._reach(a, b)))
                    self.notches.append(known)
            else:
                corners, self.centre = _hull(container, numbers)
                self.limits, self.notches = self._sides(corners), []
        self.sides = len(self.limits) - sum(map(len, self.notches))
        self.rough = [(float(m.a), float(m.b), float(m.room), tuple(map(float, m.reach))) for m in self.limits]
        self.bases = self._bases()
        self.uses = [[(t, w) for t, w in self.bases if i in t] for i in range(len(self.rough))]
        self.steps = [tuple(map(float, step)) for step in (self.first, self.second)]
        self.places = [(float(x), float(y)) for x, y, _k in self.cell]
        self.points = [[(float(x), float(y)) for x, y in outline] for outline in self.outlines]
        self.ends = [arc and [(float(x), float(y)) for x, y in arc] for arc in self.arcs]

    def _reach(self, a, b):
        """How far each piece of the cell goes in this direction."""
        return tuple(self.numbers.sqrt(a * a + b * b) if self.arcs and _faces(self.arcs[k], a, b) else max(a * x + b * y for x, y in outline)
                     for k, outline in enumerate(self.outlines))

    def _sides(self, corners):
        out = []
        for (ax, ay), (bx, by) in zip(corners, corners[1:] + corners[:1]):
            a, b = by - ay, ax - bx
            out.append(Limit(a, b, a * (ax - self.centre[0]) + b * (ay - self.centre[1]), self._reach(a, b)))
        return out

    def _normals(self, way):
        """The directions of the lines that can part a piece from a notch."""
        numbers = self.numbers
        zero, one = numbers(0), numbers(1)
        if self.piece == "circle":
            half, tall = one / 2, numbers.sqrt(3) / 2
            found = [(one, zero), (tall, half), (half, tall), (zero, one)]
            return [(x * way[0], y * way[1]) for x, y in found]
        found = [(one * way[0], zero), (zero, one * way[1])]
        if self.arcs:
            half, tall = one / 2, numbers.sqrt(3) / 2
            found += [(tall * way[0], half * way[1]), (half * way[0], tall * way[1])]
        for outline in self.outlines:
            for (ax, ay), (bx, by) in zip(outline, outline[1:] + outline[:1]):
                a, b = by - ay, ax - bx
                if float(a) * way[0] > EPS and float(b) * way[1] > EPS and all(abs(float(a * d - b * c)) > EPS for c, d in found):
                    found.append((a, b))
        return found

    def _bases(self):
        """[(limits, their weights)]: the size of a packing is the most of the sums of weight * reach, over these."""
        out = []
        for i, j in combinations(range(len(self.rough)), 2):
            (a, b, r, _), (c, d, s, _) = self.rough[i], self.rough[j]
            if abs(a * d - b * c) < EPS and a * c + b * d < 0:
                u, v = math.hypot(c, d), math.hypot(a, b)
                out.append(((i, j), (u / (u * r + v * s), v / (u * r + v * s))))
        for t in combinations(range(len(self.rough)), 3):
            (a, b, r, _), (c, d, s, _), (e, f, q, _) = (self.rough[i] for i in t)
            w = c * f - d * e, e * b - f * a, a * d - b * c
            if all(x > EPS for x in w) or all(x < -EPS for x in w):
                total = w[0] * r + w[1] * s + w[2] * q
                out.append((t, tuple(x / total for x in w)))
        return out

    # ------------------------------------------------------------------------
    # floating point

    def pieces(self, reach):
        """[(i, j, k, x, y)]: the pieces of the arrangement whose place is at most this far from the origin, and a cell."""
        (a, b), (c, d) = self.steps
        det = abs(a * d - b * c)
        reach += math.hypot(a, b) + math.hypot(c, d)
        rows, out = math.ceil(reach * math.hypot(a, b) / det), []
        for j in range(-rows, rows + 1):
            x, y = j * c, j * d
            square = a * a + b * b
            middle = -(x * a + y * b) / square
            left = reach * reach - (x + middle * a) ** 2 - (y + middle * b) ** 2
            if left <= 0:
                continue
            half = math.sqrt(left / square)
            for i in range(math.ceil(middle - half), math.floor(middle + half) + 1):
                for k, (p, q) in enumerate(self.places):
                    out.append((i, j, k, i * a + x + p, i * b + y + q))
        return out

    def values(self, reach):
        """[(place, its corners or what it asks of each limit)] of the pieces around."""
        if self.round:
            if self.piece == "circle":
                return [(p, ((p[3], p[4]),)) for p in self.pieces(reach)]
            return [(p, tuple((p[3] + x, p[4] + y) for x, y in self.points[p[2]])) for p in self.pieces(reach)]
        return [(p, [a * p[3] + b * p[4] + r[p[2]] for a, b, _room, r in self.rough]) for p in self.pieces(reach)]

    def order(self, values, x, y, most):
        """The first pieces when the container grows around its inner point, laid at (-x, -y) on the arrangement:
        [(size, place, what holds it)], to the first size with this many pieces."""
        out = []
        if self.round:
            floors = [(float(a), float(b), [float(under[t]) for under in self.under]) for t, (a, b) in enumerate(self.floors)]
            for p, corners in values:
                u, v = p[3] + x, p[4] + y
                if any(a * u + b * v + under[p[2]] < -EPS for a, b, under in floors):
                    continue
                if self.arcs and _faces(self.ends[p[2]], u, v):
                    size = math.hypot(u, v) + 1
                else:
                    size = math.sqrt(max([(u + x) ** 2 + (v + y) ** 2 for u, v in corners]))
                out.append((size, p, corners))
        else:
            slides = [(a * x + b * y, 1 / room) for a, b, room, _r in self.rough]
            sides, notches = slides[:self.sides], [(known, [slides[i] for i in known]) for known in self.notches]
            for p, asked in values:
                size, held = max([(v + d) * r for v, (d, r) in zip(asked, sides)]), []
                for known, some in notches:
                    least, i = min([((asked[i] + d) * r, i) for i, (d, r) in zip(known, some)])
                    held.append(i)
                    if least > size:
                        size = least
                out.append((size, p, (asked, held)))
        out.sort(key=lambda one: (round(one[0], 8), one[1][:3]))
        return out[:most]

    def sizes(self, order):
        """The least size of the container for the first n of these pieces, n = 1, 2 ..., wherever they lie then."""
        if self.round:
            return [one[0] for one in order]
        most, out, size = [-math.inf] * len(self.rough), [], -math.inf
        for _size, _p, (asked, held) in order:
            grown = [i for i in (*range(self.sides), *held) if asked[i] > most[i]]
            for i in grown:
                most[i] = asked[i]
            for i in grown:
                for t, weights in self.uses[i]:
                    one = 0.
                    for j, w in zip(t, weights):
                        one += w * most[j]
                    if one > size:
                        size = one
            out.append(size)
        return out

    def most(self, order):
        """What the pieces ask of each limit together, and which one asks it."""
        most, who = [-math.inf] * len(self.rough), [None] * len(self.rough)
        for _size, p, (asked, held) in order:
            for i in (*range(self.sides), *held):
                if asked[i] > most[i] + EPS:
                    most[i], who[i] = asked[i], p
        return most, who

    def held(self, most):
        """(least size, [the pairs of limits that meet where the origin may then lie], these places)."""
        size, basis = max((sum(w * most[i] for i, w in zip(t, weights)), t) for t, weights in self.bases)
        known, pairs, spots = [i for i, m in enumerate(most) if m > -math.inf], [], []
        for i, j in combinations(known, 2):
            (a, b, r, _), (c, d, s, _) = self.rough[i], self.rough[j]
            det = a * d - b * c
            if abs(det) < EPS:
                continue
            p, q = size * r - most[i], size * s - most[j]
            x, y = (p * d - q * b) / det, (a * q - c * p) / det
            if all(self.rough[k][0] * x + self.rough[k][1] * y <= size * self.rough[k][2] - most[k] + 1e-7 for k in known):
                pairs.append((i, j))
                spots.append((x, y))
        return size, basis, pairs, spots

    def better_place(self, order, x, y):
        """Where the origin lies when the container is the least one for these pieces, which are in order for the place (x, y)."""
        if not self.round:
            _size, _basis, _pairs, spots = self.held(self.most(order)[0])
            return tuple(sum(p[i] for p in spots) / len(spots) for i in (0, 1)) if spots else None
        u, v, k = x, y, 32
        for t, (a, b) in enumerate(self.floors):  # against the straight sides
            low = min(float(a) * (p[3] + u) + float(b) * (p[4] + v) + float(self.under[p[2]][t]) for _size, p, _c in order)
            u, v = u - float(a) * low, v - float(b) * low
        while len(self.floors) < 2:
            c, d, size = self._least(order[-k:], u, v)
            # The pieces left out are nearer to the middle: far enough inside, once the container has moved by this much?
            if k >= len(order) or order[-k - 1][0] + math.hypot(c - x, d - y) <= size:
                return c, d
            k *= 4
        return u, v

    def _least(self, order, x, y):
        """(x, y, size): the same for the arc alone, and y stays above a straight side."""
        points = [c for _size, _p, corners in order for c in corners]
        if self.piece not in SECTORS:
            if self.floors:
                square, x = _slide([(a, (b + y) ** 2) for a, b in points])
                return x, y, math.sqrt(square) + (self.piece == "circle")
            a, b, size, _who = _least_circle(points)
            return -a, -b, size + (self.piece == "circle")
        best, seen = (math.inf, x, y), set()
        while True:  # an arc only counts when it faces outwards: those that do from one place give the next one, until they come again
            ends = [i for i, (_s, p, _c) in enumerate(order) if _faces(self.ends[p[2]], p[3] + x, p[4] + y)]
            if seen:
                size = max(*(math.hypot(u + x, v + y) for u, v in points), *(math.hypot(order[i][1][3] + x, order[i][1][4] + y) + 1 for i in ends))
                best = min(best, (size, x, y))
            if tuple(ends) in seen:
                return *best[1:], best[0]
            seen.add(tuple(ends))
            a, b, _size = _least_around([(u, v, 0) for u, v in points] + [(order[i][1][3], order[i][1][4], 1) for i in ends], -y if self.floors else None)
            x, y = -a, -b

    def near(self, x, y):
        """The same place on the arrangement, less than a cell away from its origin: other pieces are then around it."""
        (a, b), (c, d) = self.steps
        det = a * d - b * c
        i, j = round((x * d - y * c) / det), round((a * y - b * x) / det)
        return x - i * a - j * c, y - i * b - j * d

    def starts(self):
        """Where to look for the best places: all over a cell of the arrangement, or with a piece against each straight side."""
        (a, b), (c, d) = self.steps
        if not self.floors:
            return [((i * a + j * c) / GRID, (i * b + j * d) / GRID) for i in range(GRID) for j in range(GRID)]
        out = []
        for k, (x, y) in enumerate(self.places):  # this piece is on the floor
            y += float(self.under[k][0])
            if len(self.floors) == 1:
                out += [self.near(-x - i * math.hypot(a, b) * 2 / GRID ** 2, -y) for i in range(GRID ** 2 // 2)]
                continue
            sides = {}
            for _i, _j, m, u, v in sorted(self.pieces(2 * GRID), key=lambda p: math.hypot(p[3], p[4])):  # and this one against the wall
                if v - y + float(self.under[m][0]) > -EPS:
                    sides.setdefault(round(u + float(self.under[m][1]), 9), None)
            out += [self.near(-u, -y) for u in list(sides)[:GRID ** 2 // 4]]
        return out


def _least_circle(points):
    """(x, y, radius, the two or three points on it) of the least circle around these points."""
    points = _corners(points)

    def around(some):
        if len(some) == 2:
            (a, b), (c, d) = some
            return (a + c) / 2, (b + d) / 2, math.hypot(a - c, b - d) / 2, some
        (a, b), (c, d), (e, f) = some
        c, d, e, f = c - a, d - b, e - a, f - b
        det = 2 * (c * f - d * e)
        if abs(det) < 1e-12:
            return None
        x, y = (f * (c * c + d * d) - d * (e * e + f * f)) / det, (c * (e * e + f * f) - e * (c * c + d * d)) / det
        return a + x, b + y, math.hypot(x, y), some

    if len(points) == 1:
        return *points[0], 0., points
    far = lambda circle: max(points, key=lambda p: math.hypot(p[0] - circle[0], p[1] - circle[1]))  # noqa: E731
    outside = lambda circle, p: math.hypot(p[0] - circle[0], p[1] - circle[1]) > circle[2] + 1e-10  # noqa: E731
    circle = around(points[:2])
    while True:  # each step has a larger circle, the least one around some of its points and one more
        p = far(circle)
        if not outside(circle, p):
            return circle
        some = [q for q in circle[3] if q != p]
        found = [around([q, p]) for q in some] + [around([q, r, p]) for q, r in combinations(some, 2)]
        circle = min((c for c in found if c and not any(outside(c, q) for q in some)), key=lambda c: c[2])


def _least_around(discs, line=None):
    """(x, y, radius) of the least circle around discs (x, y, their radius); line: the height where its centre must be, if any."""
    def around(some):
        """The circles that touch all of these from outside."""
        (a, b, r), rest = some[0], [(x - some[0][0], y - some[0][1], s) for x, y, s in some[1:]]
        # From the centre (x, y) to each disc: the radius less its own. The difference of two such equations is a line.
        lines = [(c, d, (c * c + d * d - s * s + r * r) / 2, s - r) for c, d, s in rest]
        if line is not None:
            lines.append((0., 1., line - b, 0.))
        if not lines:
            return [(a, b, r)]
        if len(lines) == 1:  # the centre is between the two
            (c, d, _k, _m), far = lines[0], math.hypot(*lines[0][:2])
            size = r if line is not None and not rest else (far + r + rest[0][2]) / 2
            if line is not None and not rest:
                return [(a, line, r + abs(line - b))]
            return [(a + (size - r) * c / far, b + (size - r) * d / far, size)] if far > abs(rest[0][2] - r) else []
        (c, d, k, m), (e, f, q, n) = lines[:2]
        det = c * f - d * e
        if abs(det) < 1e-12:
            return []
        x, y, u, v = (k * f - q * d) / det, (c * q - e * k) / det, (m * f - n * d) / det, (c * n - e * m) / det  # x + u * size, y + v * size
        g, h, i = u * u + v * v - 1, u * x + v * y + r, x * x + y * y - r * r
        roots = [-i / (2 * h)] if abs(g) < 1e-12 and h else [(-h + sign * math.sqrt(max(h * h - g * i, 0))) / g for sign in (1, -1)] if g and h * h - g * i > -1e-12 else []
        return [(a + x + u * size, b + y + v * size, size) for size in roots if size >= max(s for _x, _y, s in some) - 1e-12]

    def sticks(circle, disc):
        return math.hypot(disc[0] - circle[0], disc[1] - circle[1]) + disc[2] - circle[2]

    most = 3 if line is None else 2  # discs that hold a circle
    circle, held = around(discs[:1])[0], discs[:1]
    while True:  # each step has a larger circle, the least one around those that hold the last one and one more
        out = max(discs, key=lambda disc: sticks(circle, disc))
        if sticks(circle, out) <= 1e-12 or out in held:
            return circle
        some = [(size, x, y, [out, *also]) for k in range(most) for also in combinations(held, k) for x, y, size in around([out, *also])
                if all(sticks((x, y, size), disc) < 1e-11 for disc in held)]
        size, x, y, held = min(some, key=lambda one: one[0])
        circle = x, y, size


def _corners(points):
    """The corners of the hull of these points."""
    points = sorted(set(points))
    if len(points) < 3:
        return points
    out = []
    for row in (points, points[::-1]):
        some = []
        for p in row:
            while len(some) > 1 and (some[-1][0] - some[-2][0]) * (p[1] - some[-2][1]) - (some[-1][1] - some[-2][1]) * (p[0] - some[-2][0]) <= 1e-12:
                some.pop()
            some.append(p)
        out += some[:-1]
    return out


# ----------------------------------------------------------------------------
# search


@cache
def _laid(piece, container, frame):
    return Laid(piece, container, frame)


def _reach(laid, n_max):
    """How far the pieces of a container with this many of them may lie, wherever it is on the arrangement."""
    (a, b), (c, d) = laid.steps
    cell = abs(a * d - b * c) / len(laid.cell)
    if laid.round:
        parts = SECTORS.get(laid.container, 4)
        return math.sqrt(n_max * cell * 4 / parts / math.pi) + (4 / parts) * (math.hypot(a, b) + math.hypot(c, d))
    size = 1.
    while len([1 for one in laid.order(laid.values(_far(laid, size)), .1, .1, 10 ** 6) if one[0] <= size]) < n_max + 1:
        size *= 1.08
    return _far(laid, size * 1.03)


@cache
def _around_it(piece, container, frame, k):
    """The pieces around the origin, enough for 2 ** k of them."""
    laid = _laid(piece, container, frame)
    return laid.values(_reach(laid, 2 ** k))


@cache
def _span(piece, container, frame):
    """How far the points of the container of size 1 are from its inner point."""
    laid = _laid(piece, container, frame)
    if container in _NOTCHED:
        corners = _NOTCHED[container][0]
    else:
        with localcontext() as context:
            context.prec = DIGITS
            corners = _hull(container, laid.numbers)[0]
    return max(math.hypot(float(x) - float(laid.centre[0]), float(y) - float(laid.centre[1])) for x, y in corners)


def _far(laid, size):
    return size * _span(laid.piece, laid.container, laid.frame)


def explore(piece, container, n_max, frame, part=0, parts=1):
    """[(size, way)], with n as the index: the least sizes from a grid of places, one part of it."""
    if frame.lattice == "rows":
        return [(size, how and Way(frame, how, None)) for size, how in tan_rows.search(container, n_max)]
    laid = _laid(piece, container, frame)
    values, best = _around_it(piece, container, frame, n_max.bit_length()), [(math.inf, None)] * (n_max + 1)
    for x, y in laid.starts()[part::parts]:
        _improve(laid, values, best, x, y)
    return _polish(laid, values, best)


def _improve(laid, values, best, x, y):
    order = laid.order(values, x, y, len(best) - 1)
    new = False
    for n, size in enumerate(laid.sizes(order), 1):
        if size < best[n][0] - EPS:
            best[n], new = (size, Way(laid.frame, x, y)), True
    return new


def _polish(laid, values, best):
    """From the place of each best packing to the one that its own container asks for, until there is no better one."""
    seen = set()
    while True:
        places = {way for size, way in best[1:] if way and (way.x, way.y) not in seen}
        if not places:
            break
        counts = {}
        for n, (_size, way) in enumerate(best):
            if way in places:
                counts.setdefault(way, []).append(n)
        new = set()
        for way, some in counts.items():
            seen.add((way.x, way.y))
            order = laid.order(values, way.x, way.y, len(best) - 1)
            for n in some:
                spot = laid.better_place(order[:n], way.x, way.y)
                if spot:
                    spot = laid.near(*spot) if laid.round else spot
                    new.add((round(spot[0], 10), round(spot[1], 10)))
        for x, y in new - seen:
            _improve(laid, values, best, x, y)
    return best


def least(found):
    """The best of several searches, n by n; a packing of more pieces is one of fewer."""
    best = [min((some[n] for some in found), key=lambda one: one[0]) for n in range(len(found[0]))]
    for n in range(len(best) - 2, 0, -1):
        if best[n + 1][0] < best[n][0] - EPS:
            best[n] = best[n + 1]
    return best


def knows(piece, container):
    return piece in PIECES and not (piece == "x-pentomino" and tilings.knows(piece, container))


def jobs(piece, container):
    """The searches that search needs, one for each processor: (container, frame)."""
    where = [container] + sorted({part for cut in CUTS.get(container, ()) for part, _corner in cut})
    return [(one, frame) for one in where for frame in frames(piece, one)]


def finish(container, n_max, found):
    """found: {container: [what explore gives]}. What written needs, with n as the index."""
    best = least(found[container])
    for cut in CUTS.get(container, ()):
        steps = {part: least(found[part]) for part, _corner in cut}
        # Each size where a rectangle has room for one more piece.
        sizes = sorted((size, i, n) for i, (part, _corner) in enumerate(cut) for n, (size, _way) in enumerate(steps[part]) if n)
        have = [0] * len(cut)
        for size, i, n in sizes[:n_max]:
            have[i] = n
            total = sum(have)
            if total <= n_max and size < best[total][0] - EPS:
                best[total] = size, tuple((part, corner, m, steps[part][m][1]) for (part, corner), m in zip(cut, have) if m)
    return least([best])


def search(piece, container, n_max):
    """[(size, how)], with n as the index: what written needs."""
    found = {}
    for where, frame in jobs(piece, container):
        found.setdefault(where, []).append(explore(piece, where, n_max, frame))
    return finish(container, n_max, found)


# ----------------------------------------------------------------------------
# writing


def written(piece, container, n, packing):
    """n pieces of a packing that search gives, as rows.py reads it."""
    _size, way = packing
    if isinstance(way, Way):
        size, numbers, parts = _write(piece, container, n, way)
        return _document(numbers, size, parts)
    some = [(corner, _write(piece, part, m, one)) for part, corner, m, one in way]
    size = max((one[0] for _corner, one in some), key=float)
    parts, left = [], n
    for corner, (_size, numbers, rows) in some:
        for frame, along, lines in rows:
            moved = []
            for x, y, quarter, count in lines:
                count = min(count, left)
                left -= count
                if count:
                    moved.append((x + numbers(corner[0]) * size, y + numbers(corner[1]) * size, quarter, count))
            parts.append((frame, along, moved))
    return _document(some[0][1][1], size, parts)


def _document(numbers, size, parts):
    out = []
    for frame, along, lines in parts:
        rows = [[numbers.write(x), numbers.write(y), quarter, count, 1 if count > 1 else 0] for x, y, quarter, count in lines]
        out.append({"along": [_factor(numbers.write(a)) if numbers.exact else _factor("{:.17f}".format(a)) for a in along],
                    **({"turn": frame.turn} if frame.turn else {}), "rows": rows})
    side = size if isinstance(size, str) else numbers.write(size, True)
    found = {"side": side, **(out[0] if len(out) == 1 else {"parts": out})}
    name = numbers.field.name
    return found if name == "Q" or numbers.optional and name == "Q(sqrt2)" and "sqrt" not in str(found) else {"field": name, **found}


def _factor(word):
    """A number that can be multiplied as it is written."""
    return "(%s)" % word if any(sign in word[1:] for sign in "+-") else word


def _write(piece, container, n, way):
    """(size, numbers, [(frame, step along the rows, [(x, y, quarter, count)])]), in the place of the container."""
    if way.frame.lattice == "rows":
        numbers = Numbers(piece, container, None)
        size, parts = tan_rows.written(container, n, way.x, numbers)
        return size, numbers, [(way.frame._replace(turn="sqrt(2)-1" if tilted else None), tan_rows.step(tilted, stands, numbers), lines)
                               for (tilted, stands), lines in parts.items()]
    laid = _laid(piece, container, way.frame)
    numbers = laid.numbers
    order = laid.order(_around_it(piece, container, way.frame, n.bit_length()), way.x, way.y, n)
    with localcontext() as context:
        context.prec = DIGITS
        wide = numbers(1) if numbers.exact else SPREAD
        first, second = (tuple(wide * x for x in step) for step in (laid.first, laid.second))
        cell = [(wide * x, wide * y) for x, y, _k in laid.cell]
        if piece == "tan" and not numbers.exact:  # the middle of each one of a pair moves, not that of their square
            gaps = _turned([(x * (wide - 1) / 6, y * (wide - 1) / 6) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))], *laid.turning)
            cell = [tuple(p + d for p, d in zip(place, gaps[laid.cell[k][2]])) for k, place in enumerate(cell)]
        if piece in SECTORS:  # the same: a point inside each piece is what moves, for sides that touch to come apart
            cell = [tuple(p + (wide - 1) * sum(q[t] for q in outline) / 4 for t, p in enumerate(place)) for place, outline in zip(cell, laid.outlines)]

        def place(p):
            i, j, k = p[:3]
            return tuple(i * first[t] + j * second[t] + cell[k][t] for t in (0, 1))

        if laid.floors or laid.round and piece in SECTORS:
            size, x, y = _with_arcs(laid, order, place, way)
        else:
            size, x, y = _around(laid, order, place) if laid.round else _between(laid, order, place)
        shown = size
        if not laid.round:
            x, y = x + size * laid.centre[0], y + size * laid.centre[1]
        lines, groups = [], {}
        for _size, (i, j, k, _x, _y), _held in order:
            groups.setdefault((k, j), []).append(i)
        for (k, j), some in sorted(groups.items()):
            some.sort()
            start = previous = some[0]
            for i in [*some[1:], None]:
                if i is None or i != previous + 1:
                    u, v = place((start, j, k))
                    quarter = _quarter(piece, laid.cell[k][2] + laid.frame.quarter) if piece != "circle" else 0
                    lines.append((u + x, v + y, quarter, previous - start + 1))
                    start = i
                previous = i
    frame = laid.frame._replace(turn=None) if piece == "circle" else laid.frame
    return shown, numbers, [(frame, first, lines)]


def _between(laid, order, place):
    """(size, x, y) in a container with sides, exactly for these numbers."""
    most, who = laid.most(order)
    _size, basis, pairs, _spots = laid.held(most)
    asked = {}
    for i, limit in enumerate(laid.limits):
        if who[i]:
            # With decimals, several pieces that ask the same are not quite in line.
            some = [who[i]] if laid.numbers.exact else [p for _s, p, (asks, held) in order if (i < laid.sides or i in held) and asks[i] > most[i] - EPS]
            asked[i] = max((limit.a * u + limit.b * v + limit.reach[p[2]] for p in some for u, v in [place(p)]), key=float if laid.numbers.exact else None)
    some = [laid.limits[i] for i in basis]
    if len(basis) == 2:  # opposite sides: the second one is the first, turned over and times something
        a, b = some
        times = -(a.a / b.a if abs(float(b.a)) > EPS else a.b / b.b)
        size = (asked[basis[0]] + times * asked[basis[1]]) / (a.room + times * b.room)
    else:
        a, b, c = some
        w = b.a * c.b - b.b * c.a, c.a * a.b - c.b * a.a, a.a * b.b - a.b * b.a
        size = sum(x * asked[i] for x, i in zip(w, basis)) / sum(x * limit.room for x, limit in zip(w, some))
    spots = []
    for i, j in pairs:
        a, b = laid.limits[i], laid.limits[j]
        det = a.a * b.b - a.b * b.a
        p, q = size * a.room - asked[i], size * b.room - asked[j]
        spots.append(((p * b.b - q * a.b) / det, (a.a * q - b.a * p) / det))
    if laid.numbers.exact:  # the simplest one
        x, y = min(spots, key=lambda spot: (len(text(spot[0]) + text(spot[1])), float(spot[0]), float(spot[1])))
    else:
        x, y = (sum(spot[t] for spot in spots) / len(spots) for t in (0, 1))
        # Every side then holds, with room for the last digits of the places, which are rounded too.
        size = max((limit.a * x + limit.b * y + asked[i]) / limit.room for i, limit in enumerate(laid.limits) if i in asked)
        size = Decimal(laid.numbers.write(size + Decimal("1e-14"), True))
    return size, x, y


def _with_arcs(laid, order, place, way):
    """(size, x, y) with decimals: in a half or a quarter of a circle, or for pieces with an arc in a circle."""
    x, y = map(Decimal, laid.better_place(order, way.x, way.y))
    if laid.floors:  # just above each side
        low = [min(a * u + b * v + laid.under[p[2]][t] for _size, p, _c in order for u, v in [place(p)]) for t, (a, b) in enumerate(laid.floors)]
        y = Decimal("1e-14") - low[0]
        x = Decimal("1e-14") - low[1] if len(low) > 1 else x
    square, more = Decimal(0), 0
    for _size, p, _corners in order:
        u, v = place(p)
        u, v = u + x, v + y
        if laid.arcs and _faces(laid.arcs[p[2]], u, v):
            more = max(more, (u * u + v * v).sqrt() + 1)
        else:
            square = max(square, *((u + a) ** 2 + (v + b) ** 2 for a, b in laid.outlines[p[2]]))
    return "{:f}".format((max(more, square.sqrt()) + Decimal("1e-13")).quantize(Decimal("1e-12"), ROUND_CEILING)), x, y


def _around(laid, order, place):
    """(size, x, y) in a circle: the size as it is written."""
    numbers, corners, float_corners = laid.numbers, {}, []
    for _size, p, points in order:
        for t, point in enumerate(points):
            corners[point] = p, t
            float_corners.append(point)
    _x, _y, _r, some = _least_circle(float_corners)

    def corner(point):
        p, t = corners[point]
        u, v = place(p)
        dx, dy = laid.outlines[p[2]][t] if laid.outlines[p[2]] else (numbers(0), numbers(0))
        return u + dx, v + dy

    exact = [corner(point) for point in some]
    if len(exact) == 1:
        x, y = exact[0]
    elif len(exact) == 2:
        x, y = ((exact[0][t] + exact[1][t]) / 2 for t in (0, 1))
    else:
        (a, b), (c, d), (e, f) = exact
        c, d, e, f = c - a, d - b, e - a, f - b
        det = 2 * (c * f - d * e)
        x, y = a + (f * (c * c + d * d) - d * (e * e + f * f)) / det, b + (c * (e * e + f * f) - e * (c * c + d * d)) / det
    square = max(((u - x) * (u - x) + (v - y) * (v - y) for u, v in exact), key=float)
    if numbers.exact:
        rational = square.rational()
        if rational is not None:
            size = _root(rational)
        else:
            size = "sqrt(%s)" % text(square)
        if len(size) <= 32:
            return size, -x, -y
        return "{:f}".format((_decimal(square).sqrt() + Decimal("1e-13")).quantize(Decimal("1e-12"), ROUND_CEILING)), -x, -y
    more = 1 if laid.piece == "circle" else 0
    return "{:f}".format((square.sqrt() + more + Decimal("1e-13")).quantize(Decimal("1e-12"), ROUND_CEILING)), -x, -y


def _root(square):
    """The square root of a fraction, as short as it gets."""
    top, low = square.numerator * square.denominator, square.denominator
    out, d = 1, 2
    while d * d <= top:
        while top % (d * d) == 0:
            top, out = top // (d * d), out * d
        d += 1
    out = F(out, low)
    if top == 1:
        return str(out)
    return ("" if out.numerator == 1 else "%d*" % out.numerator) + "sqrt(%d)" % top + ("" if out.denominator == 1 else "/%d" % out.denominator)
