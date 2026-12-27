"""Checking a certificate: n pieces placed in a container, exactly.

A certificate is valid when, with exact arithmetic,
  1. every piece lies in the closed container, and
  2. any two pieces have disjoint interiors (contact is allowed).
Pieces are cut into convex parts: polygons, or a disc. The container is a
convex polygon or a disc, less its notches: one for an L, two for a T, four for
a cross. FORMAT.md § 8 explains why the tests below are complete. No tolerance
is used: a single overlap of 10**-30 is an overlap.
"""

from __future__ import annotations

from fractions import Fraction
from math import sqrt

from .numbers import FIELDS, NotInFieldError, ParseError, UndecidedError, compare, evaluate, evaluate_square, keeps_its_value
from .shapes import CONTAINERS, PIECES, Disc, container_shape, piece_parts
from .sieve import Sieve, plain

MAX_PIECES = 2000
MAX_SIDE = 10 ** 6  # in units: far above any case, and small enough to be displayed
MIN_UNIT = Fraction(1, 10 ** 6)  # the site draws in double precision
MAX_VALUE = 200  # characters of side and of unit; those of real packings have 80 at most


class CertificateError(ValueError):
    pass


class Result:
    """Outcome of a check. valid is True only if everything was proved."""

    def __init__(self):
        self.valid = False
        self.errors = []
        self.side = None       # size of the container in piece units (a float, to be shown), when readable
        self.field = None

    def fail(self, message):
        self.errors.append(message)
        return self

    def __repr__(self):
        return "Result(valid=%s, errors=%r)" % (self.valid, self.errors[:3])


def rotation(quarter, turn):
    """Exact (cos, sin) of quarter * 90 deg + 2 * atan(turn)."""
    t2 = turn * turn
    d = 1 + t2
    c, s = (1 - t2) / d, (2 * turn) / d
    for _ in range(quarter):
        c, s = -s, c
    return c, s


def place(part, x, y, c, s, unit):
    def move(u, v):
        return x + unit * (c * u - s * v), y + unit * (s * u + c * v)

    if isinstance(part, Disc):
        return Disc(*move(part.x, part.y), unit * part.r)
    return [move(u, v) for u, v in part]


def _moved(part, x, y):
    if isinstance(part, Disc):
        return Disc(part.x + x, part.y + y, part.r, part.r2)
    return [(u + x, v + y) for u, v in part]


def cross(o, a, b):
    """(a - o) x (b - o): > 0 when b is to the left of the line o -> a."""
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def turn(o, a, b):
    """The sign of cross(o, a, b): 1 when b is to the left of the line o -> a, 0 on it, -1 to the right.

    The integer bounds of the coordinates settle most cases: when the two products
    of the cross product lie in intervals without a common point, their difference has
    the sign of the intervals. The others are computed exactly."""
    (ox0, ox1), (oy0, oy1) = o[0].bounds(), o[1].bounds()
    (ax0, ax1), (ay0, ay1) = a[0].bounds(), a[1].bounds()
    (bx0, bx1), (by0, by1) = b[0].bounds(), b[1].bounds()
    p0, p1 = _product(ax0 - ox1, ax1 - ox0, by0 - oy1, by1 - oy0)
    q0, q1 = _product(ay0 - oy1, ay1 - oy0, bx0 - ox1, bx1 - ox0)
    if p0 > q1:
        return 1
    if p1 < q0:
        return -1
    return cross(o, a, b).sign()


def _product(a0, a1, b0, b1):
    """Bounds of the products of a number of [a0, a1] and a number of [b0, b1]."""
    ends = a0 * b0, a0 * b1, a1 * b0, a1 * b1
    return min(ends), max(ends)


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def distance2(a, b):
    """The square of the distance between two points."""
    dx, dy = a[0] - b[0], a[1] - b[1]
    return dx * dx + dy * dy


def inside(part, hull):
    """Is a convex part (a polygon or a disc) in a closed convex polygon or disc?"""
    if isinstance(hull, Disc):
        centre = (hull.x, hull.y)
        if isinstance(part, Disc):
            room = hull.r - part.r
            return room.sign() >= 0 and distance2((part.x, part.y), centre) <= room * room
        return all(distance2(v, centre) <= hull.r2 for v in part)
    if isinstance(part, Disc):
        c, r2 = (part.x, part.y), part.r2
        for a, b in edges(hull):
            d = cross(a, b, c)  # distance from c to the edge line, times the length of the edge
            if d.sign() < 0 or d * d < r2 * distance2(a, b):
                return False
        return True
    return all(turn(a, b, v) >= 0 for a, b in edges(hull) for v in part)


def separated(p, q):
    """Do two convex parts (polygons, counterclockwise, or discs) have disjoint interiors?"""
    if isinstance(p, Disc):
        if isinstance(q, Disc):
            r = p.r + q.r
            return distance2((p.x, p.y), (q.x, q.y)) >= r * r
        return _disc_apart(p, q)
    if isinstance(q, Disc):
        return _disc_apart(q, p)
    return any(all(turn(a, b, v) <= 0 for v in other) for one, other in ((p, q), (q, p)) for a, b in edges(one))


def _disc_apart(disc, polygon):
    """Is the centre of the disc out of the polygon, and no nearer to it than the radius?"""
    c, r2 = (disc.x, disc.y), disc.r2
    out = False
    for a, b in edges(polygon):
        d = cross(a, b, c)
        out = out or d.sign() < 0
        # The point of the edge nearest to c is a, b, or the foot of the perpendicular.
        # When it is a, the edge that ends there decides: every corner is seen once.
        length2 = distance2(a, b)
        along = (c[0] - a[0]) * (b[0] - a[0]) + (c[1] - a[1]) * (b[1] - a[1])
        if along >= length2:
            near = distance2(b, c) < r2
        else:
            near = along.sign() > 0 and d * d < r2 * length2
        if near:
            return False
    return out


def _box(part):
    """Integers (left, right, bottom, top) around the part enlarged 2**64 times."""
    if isinstance(part, Disc):
        corners = [(part.x - part.r, part.y - part.r), (part.x + part.r, part.y + part.r)]
    else:
        corners = part
    xs = [v[0].bounds() for v in corners]
    ys = [v[1].bounds() for v in corners]
    return (min(x[0] for x in xs), max(x[1] for x in xs), min(y[0] for y in ys), max(y[1] for y in ys))


def _boxes_apart(a, b):
    """Strictly separated boxes: a proof of disjointness on its own."""
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def _read(text, field, what, scale=1.0, squared=False):
    """The value of a number string, or its square. scale: see keeps_its_value."""
    if not isinstance(text, str):
        raise CertificateError("%s must be a string such as \"0.25\", got %r" % (what, text))
    try:
        value = evaluate_square(text, field) if squared else evaluate(text, field)
        shown = keeps_its_value(text, sqrt(value) if squared else float(value), scale)
    except (ParseError, NotInFieldError, ZeroDivisionError) as e:
        raise CertificateError("%s: %s" % (what, e)) from None
    except OverflowError:
        shown = False
    if not shown:
        raise CertificateError("%s: too large, or lost to rounding in double precision; write it in a simpler form" % what)
    return value


def check_certificate(case, cert, fits=False):
    """Check a certificate for a case {piece, container, n}. Returns a Result.
    fits: its pieces have been checked in this container, with other ones perhaps: they fit without another look."""
    res = Result()
    try:
        _check(case, cert, res, fits)
    except CertificateError as e:
        res.fail(str(e))
    except UndecidedError as e:  # never expected; the certificate is then not proved valid
        res.fail("not proved: %s" % e)
    res.valid = not res.errors
    return res


def _check(case, cert, res, fits):
    if not isinstance(case, dict) or not isinstance(cert, dict):
        raise CertificateError("case and certificate must be JSON objects")
    piece, container, n = case.get("piece"), case.get("container"), case.get("n")
    if piece not in PIECES:
        raise CertificateError("unknown piece %r (known: %s)" % (piece, ", ".join(PIECES)))
    if container not in CONTAINERS:
        raise CertificateError("unknown container %r (known: %s)" % (container, ", ".join(CONTAINERS)))
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= MAX_PIECES:
        raise CertificateError("n must be an integer from 1 to %d" % MAX_PIECES)
    unknown = set(cert) - {"field", "unit", "side", "placements", "credit", "note"}
    if unknown:
        raise CertificateError("unknown certificate keys: %s" % ", ".join(sorted(unknown)))

    name = cert.get("field", "Q")
    if not isinstance(name, str) or name not in FIELDS:
        raise CertificateError("unknown field %r (known: %s)" % (name, ", ".join(FIELDS)))
    field = FIELDS[name]
    res.field = field
    for key in ("side", "unit"):  # together they are the value that the site shows
        if isinstance(cert.get(key), str) and len(cert[key]) > MAX_VALUE:
            raise CertificateError("%s must have at most %d characters" % (key, MAX_VALUE))
    unit = _read(cert.get("unit", "1"), field, "unit", 0.0)
    if unit < MIN_UNIT:
        raise CertificateError("unit must be at least 0.000001")
    scale = float(unit)
    # A polygon is in a circle when its corners are: that takes the square of the radius
    # only, and sqrt(65)/2 is a side for rational coordinates.
    squared = container == "circle" and piece != "circle"
    side = _read(cert.get("side"), field, "side", scale, squared)
    if side.sign() <= 0 or squared and compare(cert["side"], "0") != 1:
        raise CertificateError("side must be positive")
    if side > (MAX_SIDE * unit) * (MAX_SIDE * unit if squared else 1):
        raise CertificateError("side must be at most %d units" % MAX_SIDE)
    res.side = (sqrt(side) if squared else float(side)) / scale

    try:
        unit_parts = piece_parts(piece, field)
        hull, notches = (Disc(field(0), field(0), None, side), []) if squared else container_shape(container, side, field)
    except NotInFieldError as e:
        raise CertificateError(str(e)) from None

    pls = cert.get("placements")
    if not isinstance(pls, list):
        raise CertificateError("placements must be a list")
    if len(pls) != n:
        raise CertificateError("%d placements for n = %d" % (len(pls), n))
    if fits:
        return

    sieve, read, exact, turned = Sieve(unit_parts, unit, hull, notches), {}, {}, {}

    def number(text, what, scale):
        """As _read, but (p, q) for a decimal p / q. The other ones often come more than once."""
        value = plain(text)
        if value is None:
            value = read.get((text, scale)) if isinstance(text, str) else None
        if value is None:
            value = read[text, scale] = _read(text, field, what, scale)
        return value

    def parts_of(i):
        """The piece, in exact numbers."""
        if i not in exact:
            x, y, t, q = places[i]
            x, y, t = (field(Fraction(*v)) if type(v) is tuple else v for v in (x, y, t))
            if (t, q) not in turned:
                turned[t, q] = [place(part, field(0), field(0), *rotation(q, t), unit) for part in unit_parts]
            exact[i] = [(part, _box(part)) for part in (_moved(part, x, y) for part in turned[t, q])]
        return exact[i]

    places = []  # per piece: x, y, turn, quarter
    for i, pl in enumerate(pls):
        name = "piece %d" % (i + 1)
        if not isinstance(pl, dict):
            raise CertificateError("%s: a placement is an object {x, y, turn, quarter}" % name)
        extra = set(pl) - {"x", "y", "turn", "quarter"}
        if extra:
            raise CertificateError("%s: unknown keys %s" % (name, ", ".join(sorted(extra))))
        q = pl.get("quarter", 0)
        if not isinstance(q, int) or isinstance(q, bool) or not 0 <= q <= 3:
            raise CertificateError("%s: quarter must be 0, 1, 2 or 3" % name)
        x = number(pl.get("x"), name + " x", scale)
        y = number(pl.get("y"), name + " y", scale)
        t = number(pl.get("turn", "0"), name + " turn", 1.0)
        places.append((x, y, t, q))
        if not sieve.add(x, y, t, q) and not all(inside(part, hull) and all(separated(part, notch) for notch in notches) for part, _box in parts_of(i)):
            res.fail("%s is not inside the container" % name)
        if len(res.errors) >= 10:
            return

    for i, j in sieve.unsettled():
        for pa, ba in parts_of(i):
            if all(_boxes_apart(ba, bb) or separated(pa, pb) for pb, bb in parts_of(j)):
                continue
            res.fail("pieces %d and %d overlap" % (i + 1, j + 1))
            if len(res.errors) >= 10:
                return
            break


__all__ = ["check_certificate", "CertificateError", "Result", "rotation", "inside", "separated"]
