"""What integers prove of a packing. The rest goes to the exact numbers of verify.py.

Every length is written as a whole number of 10**-30, with a bound of what this rounding loses: nothing for a
decimal of thirty digits at most. "Yes" is then a proof: the piece is in the container, the two pieces are apart,
whatever the rounded digits are. "No" only means that these digits do not tell. Exact contacts between irrational
numbers are of this kind, and overlaps.
"""

from __future__ import annotations

import re
from collections import defaultdict
from math import isqrt

from .shapes import Disc, Ellipse, Sector

DIGITS = 30
ONE = 10 ** DIGITS
PLAIN = re.compile(r"(-?[0-9]{1,20})(?:\.([0-9]{1,%d})|/([1-9][0-9]{0,19}))?" % DIGITS, re.ASCII)
TENS = [10 ** k for k in range(DIGITS + 1)]


def plain(text):
    """(p, q), the number p / q that a decimal or a fraction is, or None for any other text."""
    m = PLAIN.fullmatch(text) if isinstance(text, str) else None
    if not m:
        return None
    whole, digits, below = m.groups("")
    return (int(whole), int(below)) if below else (int(whole + digits), TENS[len(digits)])


def fixed(num, one=ONE):
    """(v, e): v <= num * one <= v + e, all integers. num: a Num."""
    q = num.rational()
    if q is not None:
        v, rest = divmod(q.numerator * one, q.denominator)
        return v, 1 if rest else 0
    bits = max(num.field.bits, one.bit_length() + 32)
    while True:
        lo, hi, scale = num._enclose(bits)
        v, top = lo * one // scale, -(-hi * one // scale)
        if top - v <= 2:
            return v, top - v
        bits *= 2


class Sieve:
    """The pieces of one packing, added one after the other."""

    def __init__(self, unit_parts, unit, hull, notches):
        """unit_parts, hull, notches: as shapes.py gives them, unit: a Num."""
        self.near = []  # by piece: (x, y, parts, rounded), or None when only the exact numbers can tell. A disc has no parts, a sector its turn
        self.disc = isinstance(unit_parts[0], Disc)
        self.sector = isinstance(unit_parts[0], Sector)
        self.half = self.sector and unit_parts[0].b[0].sign() < 0  # of a disc: else a quarter
        errors = [0]

        def number(v):
            v, e = fixed(v)
            errors[0] = max(errors[0], e)
            return v

        if self.disc:
            self.radius = number(unit * unit_parts[0].r)
            self.parts, reach = None, self.radius
        else:
            self.parts = [[(number(unit * x), number(unit * y)) for x, y in part] for part in unit_parts]
            reach = max(isqrt(x * x + y * y) for part in self.parts for x, y in part) + 2
        self.sharp = not errors[0]  # the piece is written without any rounding
        self.oval = None  # below the squares of the two half-axes of an ellipse
        self.round, walls = None, []  # a sector has both: its arc, and its two radii, from its centre to one end and back from the other
        if isinstance(hull, Disc):
            r2 = fixed(hull.r2, ONE * ONE)[0]
            self.round = radius, _ = isqrt(r2), r2
            span = radius + 1
            if isinstance(hull, Sector):
                walls = [(0, 0, *(sign * number(c) * radius // ONE for c in end)) for sign, end in ((1, hull.a), (-1, hull.b))]
        elif isinstance(hull, Ellipse):
            self.oval = tuple(fixed(v, ONE * ONE)[0] for v in (hull.a2, hull.b2))
            span = isqrt(max(self.oval)) + 1
        else:
            corners = [(number(x), number(y)) for x, y in hull]
            span = max(abs(c) for p in corners for c in p)
            walls = [(ax, ay, bx - ax, by - ay) for (ax, ay), (bx, by) in zip(corners, corners[1:] + corners[:1])]
        self.notches = [[(number(x), number(y)) for x, y in notch] for notch in notches]
        # A turned corner is x + c * u - s * v. Any number loses 2 at most here: a product loses 2 for u, 2 * size for c,
        # less than 1 for both, the last division 1, and x 2.
        size = reach // ONE + 1
        self.lost = 2 * (2 + 2 * size + 1) + 1 + 2
        self.sharp_hull = not errors[0]  # the piece and the container are
        self.reach = reach + self.lost  # a circle of this radius around its reference point holds a piece
        self.limit = span + self.reach  # for the reference points: no other one can be in the container
        self.span = self.limit + self.reach  # for the corners
        # The error of (b - a) x (v - a), between points whose coordinates have an error of self.lost.
        self.blur = 16 * self.lost * self.span + 8 * self.lost ** 2
        self.walls = [(ax, ay, dx, dy, self._length(dx, dy)) for ax, ay, dx, dy in walls]

    def _length(self, dx, dy):
        """The length of an edge, rounded up."""
        return _root(dx * dx + dy * dy) + (0 if self.sharp_hull else 4 * self.lost)

    def add(self, x, y, turn, quarter):
        """Is this piece proved to be in the container? x, y, turn: (p, q), or a Num."""
        rounded, place = not self.sharp, []
        for v in (x, y):
            v, e = divmod(v[0] * ONE, v[1]) if type(v) is tuple else fixed(v)
            rounded = rounded or e > 0
            place.append(v)
        x, y = place
        if abs(x) > self.limit or abs(y) > self.limit:
            self.near.append(None)
            return False
        if self.disc and not self.sector:
            self.near.append((x, y, None, rounded))
            return self._disc_in(x, y, rounded)
        if type(turn) is not tuple:
            q = turn.rational()
            turn = (q.numerator, q.denominator) if q is not None else turn
        if type(turn) is tuple:
            p, q = turn
            d = q * q + p * p
            c, rest = divmod((q * q - p * p) * ONE, d)
            s, more = divmod(2 * p * q * ONE, d)
            rounded = rounded or rest > 0 or more > 0
        else:
            t2 = turn * turn
            c, s = fixed((1 - t2) / (1 + t2))[0], fixed(2 * turn / (1 + t2))[0]
            rounded = True
        for _ in range(quarter):
            c, s = -s, c
        if self.sector:
            rounded = rounded or bool(s) and bool(c)
            self.near.append((x, y, (c, s), rounded))
            return self._disc_in(x, y, rounded, (c, s))
        if s == 0 and c == ONE:
            parts = [[(x + u, y + v) for u, v in part] for part in self.parts]
        else:
            rounded = rounded or bool(s) and bool(c)
            parts = [[(x + (c * u - s * v) // ONE, y + (s * u + c * v) // ONE) for u, v in part] for part in self.parts]
        self.near.append((x, y, parts, rounded))
        return self._polygon_in(x, y, parts, rounded)

    def _polygon_in(self, x, y, parts, rounded):
        blur, reach = self.blur if rounded or not self.sharp_hull else 0, self.reach
        for ax, ay, dx, dy, length in self.walls:
            if dx * (y - ay) - dy * (x - ax) >= reach * length + blur:
                continue
            for part in parts:
                for u, v in part:
                    if dx * (v - ay) - dy * (u - ax) < blur:
                        return False
        if self.round:
            radius, r2 = self.round
            lost = self.lost if rounded else 0
            if x * x + y * y > (radius - reach - 2 * lost) ** 2 or radius < reach + 2 * lost:
                for part in parts:
                    for u, v in part:
                        if (abs(u) + lost) ** 2 + (abs(v) + lost) ** 2 > r2:
                            return False
        if self.oval:
            a2, b2 = self.oval
            lost = self.lost if rounded else 0
            if any(b2 * (abs(u) + lost) ** 2 + a2 * (abs(v) + lost) ** 2 > a2 * b2 for part in parts for u, v in part):
                return False
        for notch in self.notches:
            (x0, y0), _, (x1, y1), _ = notch
            if x + reach <= x0 or x - reach >= x1 or y + reach <= y0 or y - reach >= y1:
                continue
            if not all(self._apart(part, notch, blur) for part in parts):
                return False
        return True

    def _disc_in(self, x, y, rounded, turn=None):
        """turn: that of a sector. Where its whole disc has enough room, so does the sector."""
        lost = self.lost if rounded or not self.sharp_hull else 0
        radius = self.radius + (0 if self.sharp else 2)
        blur = self.blur if lost else 0
        for ax, ay, dx, dy, length in self.walls:
            room = dx * (y - ay) - dy * (x - ax) - blur
            if room < radius * length and not (turn and room * ONE >= radius * self._goes(turn, dy, -dx, length, lost)):
                return False
        if self.round:
            far, r2 = self.round
            room = far - radius
            if room < 0 or (abs(x) + lost) ** 2 + (abs(y) + lost) ** 2 > room * room:
                if not turn or self._faces(turn, x, y, lost):  # its furthest point is on its arc
                    return False
                if any((abs(u) + lost) ** 2 + (abs(v) + lost) ** 2 > r2 for u, v in self._corners(x, y, turn)):
                    return False
        if self.oval and not _in_oval(abs(x) + lost, abs(y) + lost, radius, *self.oval):
            return False
        for notch in self.notches:
            (x0, y0), _, (x1, y1), _ = notch
            dx, dy = max(x0 - x, x - x1) - 2 * lost, max(y0 - y, y - y1) - 2 * lost
            if max(dx, 0) ** 2 + max(dy, 0) ** 2 < radius * radius and not (turn and self._line(x, y, turn, notch, None, lost)):
                return False
        return True

    def _faces(self, turn, u, v, lost):
        """Is (u, v) a normal of the arc of a sector of this turn? "No" is a proof, whatever the rounded digits are."""
        (c, s), size = turn, lost * (abs(u) + abs(v) + ONE)
        return c * v - s * u >= -size and (self.half or c * u + s * v >= -size)

    def _goes(self, turn, u, v, length, lost):
        """How far a sector of radius 1 goes from its centre in the direction (u, v), times ONE * length, or a little more.
        length: that of (u, v), or a little more."""
        if self._faces(turn, u, v, lost):
            return ONE * length
        c, s = turn
        first, last = c * u + s * v, c * v - s * u  # to the ends of its arc
        return max(first, -first if self.half else last, 0) + lost * (abs(u) + abs(v) + ONE)

    def _corners(self, x, y, turn):
        """The ends of the arc of a sector, and its centre."""
        c, s = turn
        return [(x, y)] + [(x + self.radius * u // ONE, y + self.radius * v // ONE) for u, v in ((c, s), (-c, -s) if self.half else (-s, c))]

    def _line(self, x, y, turn, points, other, lost):
        """Is there a line between a sector and another one, of centre points[0] and turn other, or the rectangle that has these corners?
        Its normal, away from the first one, is one of those that verify.separated tries. For the proof, any one would do."""
        radius = self.radius + (0 if self.sharp else 2)
        ways = [(px - x, py - y) for px, py in (self._corners(*points[0], other) if other else points)]
        if other:
            ways += [(points[0][0] - px, points[0][1] - py) for px, py in self._corners(x, y, turn)[1:]]
        for c, s in (turn, other or (ONE, 0)):
            ways += [(c, s), (-s, c), (-c, -s), (s, -c)]
        for u, v in ways:
            room = min((px - x) * u + (py - y) * v for px, py in points) - 2 * lost * (abs(u) + abs(v))
            if room >= 0 and (u or v):
                length = _root(u * u + v * v)
                if room * ONE >= radius * (self._goes(turn, u, v, length, lost) + (self._goes(other, -u, -v, length, lost) if other else 0)):
                    return True
        return False

    @staticmethod
    def _apart(p, q, blur):
        """Is there an edge of one of these polygons with the other one on its outer side?"""
        for one, other in ((p, q), (q, p)):
            ax, ay = one[-1]
            for bx, by in one:
                dx, dy = bx - ax, by - ay
                for u, v in other:
                    if dx * (v - ay) - dy * (u - ax) > -blur:
                        break
                else:
                    return True
                ax, ay = bx, by
        return False

    def unsettled(self):
        """The pairs i < j that are not proved to be apart, in order, one after the other."""
        near, lost = self.near, 0 if self.disc and all(p and not p[3] for p in self.near) else self.lost
        reach = self.radius + (0 if self.sharp else 2) if self.disc else self.reach
        cell, far = 2 * reach + 4 * lost + 1, (2 * reach + 4 * lost) ** 2
        cells, outside = defaultdict(list), [i for i, piece in enumerate(near) if not piece]
        for i, piece in enumerate(near):
            if piece:
                cells[piece[0] // cell, piece[1] // cell].append(i)
        for i, piece in enumerate(near):
            if not piece:
                yield from ((i, j) for j in range(i + 1, len(near)))
                continue
            x, y, parts, rounded = piece
            a, b, some = x // cell, y // cell, [j for j in outside if j > i]
            for key in ((a + k, b + m) for k in (-1, 0, 1) for m in (-1, 0, 1)):
                for j in cells.get(key, ()):
                    if j > i:
                        if (near[j][0] - x) ** 2 + (near[j][1] - y) ** 2 < far:
                            some.append(j)
            for j in sorted(some):
                if not near[j] or not self._pieces_apart(piece, near[j]):
                    yield i, j

    def _pieces_apart(self, piece, other):
        (x, y, parts, rounded), (u, v, others, also) = piece, other
        if self.sector:
            return self._line(x, y, parts, [(u, v)], others, self.lost if rounded or also else 0)
        return not self.disc and all(self._apart(p, q, self.blur if rounded or also else 0) for p in parts for q in others)


def _root(square):
    """The square root of a whole number, rounded up."""
    root = isqrt(square)
    return root + (root * root < square)


def _in_oval(x, y, r, a2, b2):
    """Is the disc of centre (x, y), of radius r, in the ellipse whose half-axes have the squares a2 and b2? It is when, for some k
    larger than 1 / a2 and 1 / b2, 1 - x * x / a2 - y * y / b2 is k * (r * r - the square of the distance to the centre) or more at every
    point. The least gap between the two is then 0 or more: a number, which is the best for the k of the equation below. This k
    is found in floating point; the proof is in integers, and holds for any k."""
    u, v = 1 / a2, 1 / b2
    low = max(u, v)
    high = low + (x * u + y * v) / r
    low *= 1 + 1e-9
    while high - low > 1e-15 * high:
        k = (low + high) / 2
        if (x * u / (k - u)) ** 2 + (y * v / (k - v)) ** 2 > r * r:
            low = k
        else:
            high = k
    p, q = max(low, high).as_integer_ratio()
    a, b = p * a2 - q, p * b2 - q
    return a > 0 and b > 0 and (q + p * (x * x + y * y - r * r)) * a * b >= p * p * (x * x * a2 * b + y * y * b2 * a)
