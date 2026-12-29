"""Pieces and containers, exactly.

The same fourteen shapes serve as pieces and as containers. A piece has the unit
size; a container is the unit shape enlarged by the value of the packing.

Two containers are free: any ellipse, and any triangle. Their value is the product
of the two half-axes of the ellipse (its area over pi), and the area of the triangle.
A certificate says which one it is by one or two more lengths (DIMENSIONS).

Each piece is given in its own frame, around a reference point, in its rest
orientation (rotation 0). A placement moves that reference point to (x, y) and
turns the piece about it. Vertices are listed counterclockwise.

Shape                          reference point            rest orientation
circle, radius 1               centre                     none: every turn gives the same circle
semicircle, radius 1           centre of the circle       straight side at the bottom
quarter-circle, radius 1       centre of the circle       right angle at bottom-left
triangle, side 1               centre                     one vertex pointing right (+x), one side vertical
square, side 1                 centre                     sides horizontal and vertical
pentagon, side 1               centre                     one vertex pointing right (+x), one side vertical
hexagon, side 1                centre                     one vertex pointing right (+x), two sides horizontal
heptagon, side 1               centre                     one vertex pointing right (+x), one side vertical
octagon, side 1                centre                     two sides horizontal, two vertical
tan, legs 1                    centre of its 1 x 1 box    right angle at bottom-left
domino, 1 x 2                  centre                     long side horizontal
l-tromino, three unit squares  centre of its 2 x 2 box    cells at bottom-left, bottom-right, top-left
t-tetromino, four squares      middle of its bar          bar on top, like the letter
x-pentomino, five squares      centre                     sides horizontal and vertical

The orientations of the triangle, the square, the pentagon, the tan, the domino
and the L are those of MinMax Arena's certificates, so theirs can be read as
they are (their "radius" fixes the unit: see FORMAT.md). This was checked on
their published certificates: with any other rest orientation they overlap.
"""

from __future__ import annotations

from fractions import Fraction

from .numbers import NotInFieldError

H = Fraction(1, 2)

SHAPES = ("circle", "semicircle", "quarter-circle", "triangle", "square", "pentagon", "hexagon", "heptagon", "octagon", "tan", "domino", "l-tromino", "t-tetromino", "x-pentomino")
PIECES = SHAPES
ROUND = ("circle", "semicircle", "quarter-circle")
# The free containers, and what a certificate says of them besides their value: half the horizontal axis of an ellipse; for a
# triangle, its base and where the foot of its height is, from the left end of the base.
DIMENSIONS = {"any-ellipse": ("axis",), "any-triangle": ("base", "foot")}
FREE = tuple(DIMENSIONS)
CONTAINERS = SHAPES + FREE


class Disc:
    """The closed disc of centre (x, y) and radius r > 0. r2 is the square of r, which may be None
    when only its square is in the field."""

    __slots__ = ("x", "y", "r", "r2")

    def __init__(self, x, y, r, r2=None):
        self.x, self.y, self.r, self.r2 = x, y, r, r * r if r2 is None else r2


class Sector(Disc):
    """What is left of a disc between two radii, of directions a and b (unit vectors), counterclockwise from a to b
    by 180 degrees at most: half of a disc, or a quarter."""

    __slots__ = ("a", "b")

    def __init__(self, x, y, r, a, b, r2=None):
        super().__init__(x, y, r, r2)
        self.a, self.b = a, b

    def corners(self):
        """The ends of its arc, and its centre: a corner too, or a point of its straight side."""
        return [(self.x + self.r * u, self.y + self.r * v) for u, v in (self.a, self.b)] + [(self.x, self.y)]

    def normals(self):
        """The outer normals of its two radii."""
        (au, av), (bu, bv) = self.a, self.b
        return [(av, -au), (-bv, bu)]

    def faces(self, u, v):
        """Is (u, v) a normal of the arc? The point of the sector that is the furthest in this direction is then on the arc."""
        return (self.a[0] * v - self.a[1] * u).sign() >= 0 and (u * self.b[1] - v * self.b[0]).sign() >= 0


class Ellipse:
    """The closed ellipse around (0, 0) whose half-axes, horizontal and vertical, have the squares a2 and b2."""

    __slots__ = ("a2", "b2")

    def __init__(self, a2, b2):
        self.a2, self.b2 = a2, b2


def _sector(field, shape, radius, r2=None):
    """Half of a disc above its centre, or the quarter of it that is above and on the right."""
    zero, one = field(0), field(1)
    return Sector(zero, zero, radius, (one, zero), (-one, zero) if shape == "semicircle" else (zero, one), r2)


def _polygon(field, coords):
    return [(field(x), field(y)) for x, y in coords]


def piece_parts(piece, field):
    """The unit piece, with numbers in field: convex polygons without common
    interior points whose union is the piece, or one disc or sector."""
    if piece == "circle":
        return [Disc(field(0), field(0), field(1))]
    if piece in ("semicircle", "quarter-circle"):
        return [_sector(field, piece, field(1))]
    if piece == "triangle":
        # Circumradius 1/sqrt(3); vertices at 0, 120 and 240 degrees.
        r3 = _need_sqrt(field, 3, piece)
        return [[(r3 / 3, field(0)), (-r3 / 6, field(H)), (-r3 / 6, field(-H))]]
    if piece == "square":
        return [_polygon(field, [(-H, -H), (H, -H), (H, H), (-H, H)])]
    if piece == "pentagon":
        radius, sin72, cos72, sin36, cos36 = _pentagon(field, piece)
        return [[
            (radius, field(0)),
            (radius * cos72, radius * sin72),
            (-radius * cos36, radius * sin36),
            (-radius * cos36, -radius * sin36),
            (radius * cos72, -radius * sin72),
        ]]
    if piece == "hexagon":
        return [_hexagon(field, piece)]
    if piece == "heptagon":
        # The vertex k is at k times 360/7 degrees, which is 2 k times 180/7.
        return [[(r * c, r * s) for r, s, c in _heptagon(field, piece, range(0, 14, 2))]]
    if piece == "octagon":
        return [_octagon(field, piece)]
    if piece == "tan":
        return [_polygon(field, [(-H, -H), (H, -H), (-H, H)])]
    if piece == "domino":
        return [_polygon(field, [(-1, -H), (1, -H), (1, H), (-1, H)])]
    if piece == "l-tromino":
        return [_polygon(field, [(-1, -1), (1, -1), (1, 0), (-1, 0)]), _polygon(field, [(-1, 0), (0, 0), (0, 1), (-1, 1)])]
    if piece in ("t-tetromino", "x-pentomino"):
        bar = _polygon(field, [(-3 * H, -H), (3 * H, -H), (3 * H, H), (-3 * H, H)])
        below, above = (_polygon(field, [(-H, y), (H, y), (H, y + 1), (-H, y + 1)]) for y in (-3 * H, H))
        return [bar, below] if piece == "t-tetromino" else [bar, below, above]
    raise ValueError("unknown piece %r" % (piece,))


def container_shape(container, size, field, size2=None):
    """The container of the given size (the unit shape enlarged size times), as
    (hull, notches): a convex polygon, a disc or a sector, and the convex polygons that are cut
    out of it. Its points are those of the hull that are not in the interior of a
    notch, nor on the sides that the notch shares with the hull.
    size2: the square of the size of a round container, in place of size when only this one is in the field."""
    s = None if size is None else field(size)
    z = field(0)
    if container == "circle":
        return Disc(z, z, s, size2), []
    if container in ("semicircle", "quarter-circle"):
        return _sector(field, container, s, size2), []
    if container == "triangle":
        r3 = _need_sqrt(field, 3, "triangle container")
        return [(z, z), (s, z), (s / 2, s * r3 / 2)], []
    if container == "square":
        return [(z, z), (s, z), (s, s), (z, s)], []
    if container == "pentagon":
        # On its bottom side, one vertex up.
        radius, sin72, cos72, sin36, cos36 = _pentagon(field, "pentagon container")
        r = s * radius
        return [(-r * sin36, -r * cos36), (r * sin36, -r * cos36), (r * sin72, r * cos72), (z, r), (-r * sin72, r * cos72)], []
    if container == "hexagon":
        return [(s * x, s * y) for x, y in _hexagon(field, "hexagon container")], []
    if container == "heptagon":
        # On its bottom side, one vertex up: angles counted from the lowest point.
        return [(s * r * sin, -s * r * cos) for r, sin, cos in _heptagon(field, "heptagon container", range(1, 15, 2))], []
    if container == "octagon":
        return [(s * x, s * y) for x, y in _octagon(field, "octagon container")], []
    if container == "tan":
        return [(z, z), (s, z), (z, s)], []
    if container == "domino":
        return [(z, z), (2 * s, z), (2 * s, s), (z, s)], []
    if container == "l-tromino":
        d = 2 * s
        return _square(z, z, d), [_square(s, s, s)]
    if container == "t-tetromino":
        h = s / 2
        return [(-3 * h, -3 * h), (3 * h, -3 * h), (3 * h, h), (-3 * h, h)], [_square(x, -3 * h, s) for x in (-3 * h, h)]
    if container == "x-pentomino":
        h = s / 2
        return _square(-3 * h, -3 * h, 3 * s), [_square(x, y, s) for x in (-3 * h, h) for y in (-3 * h, h)]
    raise ValueError("unknown container %r" % (container,))


def free_container(container, value, dimensions, field):
    """The container of this value and of these dimensions (DIMENSIONS), as container_shape gives it. An ellipse is read by the
    squares of all these numbers, the only ones that it needs."""
    if container == "any-ellipse":
        (a2,) = dimensions
        return Ellipse(a2, value / a2), []
    base, foot = dimensions
    zero = field(0)
    return [(zero, zero), (base, zero), (foot, 2 * value / base)], []


def _square(x, y, side):
    return [(x, y), (x + side, y), (x + side, y + side), (x, y + side)]


def _pentagon(field, what):
    """Circumradius of the unit pentagon, 1 / (2 sin 36), and the sines and cosines of its vertices."""
    r5 = _need_sqrt(field, 5, what)
    b = _need_sqrt(field, 10 + 2 * r5, what)        # 4 sin 72
    sin36 = r5 / b                                  # sqrt(10 - 2 sqrt 5) / 4
    return 1 / (2 * sin36), b / 4, (r5 - 1) / 4, sin36, (r5 + 1) / 4


def _hexagon(field, what):
    h = _need_sqrt(field, 3, what) / 2
    one, half = field(1), field(H)
    return [(one, field(0)), (half, h), (-half, h), (-one, field(0)), (-half, -h), (half, -h)]


def _heptagon(field, what, turns):
    """(circumradius of the unit heptagon, sine, cosine) of k * 180/7 degrees, for each k of turns."""
    if not field.constants:
        raise NotInFieldError("the %s needs sin(pi/7), which the field %s does not contain" % (what, field.name))
    sin, cos = field.constants["sin(pi/7)"], field.constants["cos(pi/7)"]
    radius = 1 / (2 * sin)
    s, c, out = field(0), field(1), []
    for k in range(max(turns) + 1):
        if k in turns:
            out.append((radius, s, c))
        s, c = s * cos + c * sin, c * cos - s * sin
    return out


def _octagon(field, what):
    a = (1 + _need_sqrt(field, 2, what)) / 2        # apothem
    h = field(H)
    return [(a, -h), (a, h), (h, a), (-h, a), (-a, h), (-a, -h), (-h, -a), (h, -a)]


def _need_sqrt(field, x, what):
    try:
        return field.sqrt(field(x))
    except NotInFieldError:
        raise NotInFieldError("the %s needs sqrt(%s), which the field %s does not contain" % (what, x, field.name)) from None
