"""Checking a certificate: n pieces placed in a container, exactly.

A certificate is valid when, with exact arithmetic,
  1. every vertex of every piece lies in the closed container, and
  2. any two pieces have disjoint interiors (contact is allowed).
The container is convex, so 1 is the same as "every piece lies in the
container". For 2, pieces are cut into convex parts and two convex polygons
have disjoint interiors exactly when a line through an edge of one of them
leaves the other on its outer closed side (FORMAT.md explains why this test is
complete). No tolerance is used: a single overlap of 10**-30 is an overlap.
"""

from __future__ import annotations

from .numbers import FIELDS, NotInFieldError, ParseError, UndecidedError, evaluate
from .shapes import CONTAINERS, PIECES, container_polygon, piece_shape

MAX_PIECES = 2000
BOX_BITS = 64


class CertificateError(ValueError):
    pass


class Result:
    """Outcome of a check. valid is True only if everything was proved."""

    def __init__(self):
        self.valid = False
        self.errors = []
        self.side = None       # container side in piece units (a Num), when readable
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


def place(points, x, y, c, s, unit):
    return [(x + unit * (c * u - s * v), y + unit * (s * u + c * v)) for u, v in points]


def cross(o, a, b):
    """(a - o) x (b - o): > 0 when b is to the left of the line o -> a."""
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def inside(point, polygon):
    """Is the point in the closed convex polygon (counterclockwise)?"""
    k = len(polygon)
    return all(cross(polygon[i], polygon[(i + 1) % k], point).sign() >= 0 for i in range(k))


def separated(p, q):
    """Do convex polygons p and q (counterclockwise) have disjoint interiors?"""
    for a_poly, b_poly in ((p, q), (q, p)):
        k = len(a_poly)
        for i in range(k):
            a, b = a_poly[i], a_poly[(i + 1) % k]
            if all(cross(a, b, v).sign() <= 0 for v in b_poly):
                return True
    return False


def _box(polygon):
    xs = [v[0].enclose(BOX_BITS) for v in polygon]
    ys = [v[1].enclose(BOX_BITS) for v in polygon]
    return (min(x[0] for x in xs), max(x[1] for x in xs), min(y[0] for y in ys), max(y[1] for y in ys))


def _boxes_apart(a, b):
    """Strictly separated boxes: a proof of disjointness on its own."""
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def _read(text, field, what):
    if not isinstance(text, str):
        raise CertificateError("%s must be a string such as \"0.25\", got %r" % (what, text))
    try:
        return evaluate(text, field)
    except (ParseError, NotInFieldError, ZeroDivisionError) as e:
        raise CertificateError("%s: %s" % (what, e)) from None


def check_certificate(case, cert):
    """Check a certificate for a case {piece, container, n}. Returns a Result."""
    res = Result()
    try:
        _check(case, cert, res)
    except CertificateError as e:
        res.fail(str(e))
    except UndecidedError as e:  # never expected; the certificate is then not proved valid
        res.fail("not proved: %s" % e)
    res.valid = not res.errors
    return res


def _check(case, cert, res):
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

    field = FIELDS.get(cert.get("field", "Q"))
    if field is None:
        raise CertificateError("unknown field %r (known: %s)" % (cert.get("field"), ", ".join(FIELDS)))
    res.field = field
    unit = _read(cert.get("unit", "1"), field, "unit")
    side = _read(cert.get("side"), field, "side")
    if unit.sign() <= 0:
        raise CertificateError("unit must be positive")
    if side.sign() <= 0:
        raise CertificateError("side must be positive")
    res.side = side / unit

    try:
        shape = piece_shape(piece, field)
        box = container_polygon(container, side, field)
    except NotInFieldError as e:
        raise CertificateError(str(e)) from None

    pls = cert.get("placements")
    if not isinstance(pls, list):
        raise CertificateError("placements must be a list")
    if len(pls) != n:
        raise CertificateError("%d placements for n = %d" % (len(pls), n))

    pieces = []  # per piece: list of (part polygon, box)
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
        x = _read(pl.get("x"), field, name + " x")
        y = _read(pl.get("y"), field, name + " y")
        t = _read(pl.get("turn", "0"), field, name + " turn")
        c, s = rotation(q, t)
        parts = [place(part, x, y, c, s, unit) for part in shape.parts]
        for part in parts:
            for v in part:
                if not inside(v, box):
                    res.fail("%s is not inside the container" % name)
                    break
            else:
                continue
            break
        pieces.append([(part, _box(part)) for part in parts])
        if len(res.errors) >= 10:
            return

    for i in range(n):
        for j in range(i + 1, n):
            for pa, ba in pieces[i]:
                if all(_boxes_apart(ba, bb) or separated(pa, pb) for pb, bb in pieces[j]):
                    continue
                res.fail("pieces %d and %d overlap" % (i + 1, j + 1))
                if len(res.errors) >= 10:
                    return
                break


__all__ = ["check_certificate", "CertificateError", "Result", "rotation", "separated", "inside"]
