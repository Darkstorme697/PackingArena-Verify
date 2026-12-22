"""Pieces and containers, exactly.

The same nine shapes serve as pieces and as containers. A piece has the unit
size; a container is the unit shape enlarged by the value of the packing.

Each piece is given in its own frame, around a reference point, in its rest
orientation (rotation 0). A placement moves that reference point to (x, y) and
turns the piece about it. Vertices are listed counterclockwise.

Shape                          reference point            rest orientation
circle, radius 1               centre                     none: every turn gives the same circle
triangle, side 1               centre                     one vertex pointing right (+x), one side vertical
square, side 1                 centre                     sides horizontal and vertical
pentagon, side 1               centre                     one vertex pointing right (+x), one side vertical
hexagon, side 1                centre                     one vertex pointing right (+x), two sides horizontal
octagon, side 1                centre                     two sides horizontal, two vertical
tan, legs 1                    centre of its 1 x 1 box    right angle at bottom-left
domino, 1 x 2                  centre                     long side horizontal
l-tromino, three unit squares  centre of its 2 x 2 box    cells at bottom-left, bottom-right, top-left

The orientations of the triangle, the square, the pentagon, the tan, the domino
and the L are those of MinMax Arena's certificates, so theirs can be read as
they are (their "radius" fixes the unit: see FORMAT.md). This was checked on
their published certificates: with any other rest orientation they overlap.
"""

from __future__ import annotations

from fractions import Fraction

from .numbers import NotInFieldError

H = Fraction(1, 2)

SHAPES = ("circle", "triangle", "square", "pentagon", "hexagon", "octagon", "tan", "domino", "l-tromino")
PIECES = CONTAINERS = SHAPES


class Disc:
    """The closed disc of centre (x, y) and radius r > 0. r2 is the square of r, which may be None
    when only its square is in the field."""

    __slots__ = ("x", "y", "r", "r2")

    def __init__(self, x, y, r, r2=None):
        self.x, self.y, self.r, self.r2 = x, y, r, r * r if r2 is None else r2


def _polygon(field, coords):
    return [(field(x), field(y)) for x, y in coords]


def piece_parts(piece, field):
    """The unit piece, with numbers in field: convex polygons without common
    interior points whose union is the piece, or one disc."""
    if piece == "circle":
        return [Disc(field(0), field(0), field(1))]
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
    if piece == "octagon":
        return [_octagon(field, piece)]
    if piece == "tan":
        return [_polygon(field, [(-H, -H), (H, -H), (-H, H)])]
    if piece == "domino":
        return [_polygon(field, [(-1, -H), (1, -H), (1, H), (-1, H)])]
    if piece == "l-tromino":
        return [_polygon(field, [(-1, -1), (1, -1), (1, 0), (-1, 0)]), _polygon(field, [(-1, 0), (0, 0), (0, 1), (-1, 1)])]
    raise ValueError("unknown piece %r" % (piece,))


def container_shape(container, size, field):
    """The container of the given size (the unit shape enlarged size times), as
    (hull, notch): a convex polygon or a disc, and the convex polygon that is cut
    out of it, or None. Its points are those of the hull that are not in the
    interior of the notch, nor on the sides that the notch shares with the hull."""
    s = field(size)
    z = field(0)
    if container == "circle":
        return Disc(z, z, s), None
    if container == "triangle":
        r3 = _need_sqrt(field, 3, "triangle container")
        return [(z, z), (s, z), (s / 2, s * r3 / 2)], None
    if container == "square":
        return [(z, z), (s, z), (s, s), (z, s)], None
    if container == "pentagon":
        # On its bottom side, one vertex up.
        radius, sin72, cos72, sin36, cos36 = _pentagon(field, "pentagon container")
        r = s * radius
        return [(-r * sin36, -r * cos36), (r * sin36, -r * cos36), (r * sin72, r * cos72), (z, r), (-r * sin72, r * cos72)], None
    if container == "hexagon":
        return [(s * x, s * y) for x, y in _hexagon(field, "hexagon container")], None
    if container == "octagon":
        return [(s * x, s * y) for x, y in _octagon(field, "octagon container")], None
    if container == "tan":
        return [(z, z), (s, z), (z, s)], None
    if container == "domino":
        return [(z, z), (2 * s, z), (2 * s, s), (z, s)], None
    if container == "l-tromino":
        d = 2 * s
        return [(z, z), (d, z), (d, d), (z, d)], [(s, s), (d, s), (d, d), (s, d)]
    raise ValueError("unknown container %r" % (container,))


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


def _octagon(field, what):
    a = (1 + _need_sqrt(field, 2, what)) / 2        # apothem
    h = field(H)
    return [(a, -h), (a, h), (h, a), (-h, a), (-a, h), (-a, -h), (-h, -a), (h, -a)]


def _need_sqrt(field, x, what):
    try:
        return field.sqrt(field(x))
    except NotInFieldError:
        raise NotInFieldError("the %s needs sqrt(%s), which the field %s does not contain" % (what, x, field.name)) from None
