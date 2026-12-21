"""Pieces and containers, exactly, in piece units.

Each piece is given in its own frame, around a reference point (its centre),
in its rest orientation (rotation 0). A placement moves that reference point to
(x, y) and turns the piece about it. Vertices are listed counterclockwise.

A piece has an outline (for drawings) and convex parts (for the overlap test).
Interiors of two pieces are disjoint if and only if the interiors of every part
of one and every part of the other are disjoint (FORMAT.md, "Why the test is
complete").

Piece             reference point            rest orientation
square            centre                     sides horizontal and vertical
domino (1 x 2)    centre                     long side horizontal
l-tromino         centre of its 2 x 2 box    cells at bottom-left, bottom-right, top-left
triangle          centre                     one vertex pointing right (+x), one side vertical
pentagon          centre                     one vertex pointing right (+x), one side vertical
tan               centre of its 1 x 1 box    right angle at bottom-left

These match MinMax Arena's certificates, so theirs can be read as they are
(their "radius" fixes the unit: see FORMAT.md). This was checked on their
published certificates: with any other rest orientation they overlap.
"""

from __future__ import annotations

from fractions import Fraction

from .numbers import NotInFieldError

H = Fraction(1, 2)

# Rotation that maps each shape onto itself, in degrees.
PIECE_SYMMETRY = {"square": 90, "domino": 180, "l-tromino": 360, "triangle": 120, "pentagon": 72, "tan": 360}
CONTAINER_SYMMETRY = {"square": 90, "triangle": 120}

PIECES = tuple(PIECE_SYMMETRY)
CONTAINERS = tuple(CONTAINER_SYMMETRY)


class Shape:
    def __init__(self, outline, parts):
        self.outline = outline  # list of (x, y)
        self.parts = parts      # list of convex polygons, each a list of (x, y)


def _pts(field, coords):
    return [(field(x), field(y)) for x, y in coords]


def piece_shape(piece, field):
    """Exact outline and convex parts of a unit piece, with numbers in field."""
    if piece == "square":
        p = _pts(field, [(-H, -H), (H, -H), (H, H), (-H, H)])
        return Shape(p, [p])
    if piece == "domino":
        p = _pts(field, [(-1, -H), (1, -H), (1, H), (-1, H)])
        return Shape(p, [p])
    if piece == "tan":
        p = _pts(field, [(-H, -H), (H, -H), (-H, H)])
        return Shape(p, [p])
    if piece == "l-tromino":
        outline = _pts(field, [(-1, -1), (1, -1), (1, 0), (0, 0), (0, 1), (-1, 1)])
        bottom = _pts(field, [(-1, -1), (1, -1), (1, 0), (-1, 0)])
        top = _pts(field, [(-1, 0), (0, 0), (0, 1), (-1, 1)])
        return Shape(outline, [bottom, top])
    if piece == "triangle":
        # Circumradius 1/sqrt(3); vertices at 0, 120 and 240 degrees.
        r3 = _need_sqrt(field, 3, piece)
        p = [(r3 / 3, field(0)), (-r3 / 6, field(H)), (-r3 / 6, field(-H))]
        return Shape(p, [p])
    if piece == "pentagon":
        # Circumradius R = 1 / (2 sin 36); vertices at 0, 72, 144, 216 and 288 degrees.
        r5 = _need_sqrt(field, 5, piece)
        b = _need_sqrt(field, 10 + 2 * r5, piece)        # 4 sin 72
        sin72, cos72 = b / 4, (r5 - 1) / 4
        sin36, cos36 = r5 / b, (r5 + 1) / 4               # sin 36 = sqrt(10 - 2 sqrt 5) / 4
        radius = 1 / (2 * sin36)
        p = [
            (radius, field(0)),
            (radius * cos72, radius * sin72),
            (-radius * cos36, radius * sin36),
            (-radius * cos36, -radius * sin36),
            (radius * cos72, -radius * sin72),
        ]
        return Shape(p, [p])
    raise ValueError("unknown piece %r" % (piece,))


def container_polygon(container, side, field):
    """Exact vertices of the container of the given side, counterclockwise."""
    s = field(side)
    z = field(0)
    if container == "square":
        return [(z, z), (s, z), (s, s), (z, s)]
    if container == "triangle":
        r3 = _need_sqrt(field, 3, "triangle container")
        return [(z, z), (s, z), (s / 2, s * r3 / 2)]
    raise ValueError("unknown container %r" % (container,))


def _need_sqrt(field, x, what):
    try:
        return field.sqrt(field(x))
    except NotInFieldError:
        raise NotInFieldError("the %s needs sqrt(%s), which the field %s does not contain" % (what, x, field.name)) from None
