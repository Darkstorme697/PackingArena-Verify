"""The fourteen pieces in the fourteen containers and in the free ones: exact contacts, and random placements
compared with a second computation that shares nothing with the verifier (points
sampled on the pieces, in floating point)."""

import random
import unittest
from fractions import Fraction
from itertools import combinations
from math import atan, cos, gcd, hypot, pi, prod, radians, sin, sqrt, tan

from packing_verify.numbers import FIELDS, evaluate
from packing_verify.shapes import FREE, SHAPES
from packing_verify.verify import check_certificate, cross, never_negative, turn

TINY = "0." + "0" * 39 + "1"  # 1e-40
ROOTS = {"triangle": {3}, "hexagon": {3}, "octagon": {2}, "pentagon": {5}, "heptagon": {7}}
FIELD = {(): "Q", (2,): "Q(sqrt2)", (3,): "Q(sqrt3)", (5,): "Q(sin72)",
         (2, 3): "Q(sqrt2,sqrt3)", (2, 5): "Q(sqrt2,sin72)", (3, 5): "Q(sqrt3,sin72)",
         (7,): "Q(sin(pi/7))", (2, 7): "Q(sqrt2,sin(pi/7))", (3, 7): "Q(sqrt3,sin(pi/7))", (5, 7): "Q(sin72,sin(pi/7))"}


def field_of(*shapes):
    return FIELD[tuple(sorted(set().union(*(ROOTS.get(s, set()) for s in shapes))))]


def check(piece, container, side, placements, field=None, **lengths):
    case = {"piece": piece, "container": container, "n": len(placements)}
    return check_certificate(case, {"field": field or field_of(piece, container), "side": side, **lengths, "placements": placements})


class Contacts(unittest.TestCase):
    """Valid when the pieces touch, refused 1e-40 further."""

    def tight(self, piece, container, side, placements, field=None):
        name = "%s in %s" % (piece, container)
        self.assertEqual(check(piece, container, side, placements, field).errors, [], name)
        self.assertIn("is not inside the container", " ".join(check(piece, container, "(%s)-%s" % (side, TINY), placements, field).errors), name)

    def test_every_shape_fills_itself(self):
        r3, r5 = "sqrt(3)", "sqrt(5)"
        middle = {"triangle": {"x": "1/2", "y": r3 + "/6", "quarter": 1}, "square": {"x": "1/2", "y": "1/2"},
                  "pentagon": {"x": "0", "y": "0", "quarter": 1}, "heptagon": {"x": "0", "y": "0", "quarter": 1}, "tan": {"x": "1/2", "y": "1/2"},
                  "domino": {"x": "1", "y": "1/2"}, "l-tromino": {"x": "1", "y": "1"}}
        for shape in SHAPES:
            self.tight(shape, shape, "1", [middle.get(shape, {"x": "0", "y": "0"})])

    def test_one_disc(self):
        for container, side, x, y, field in (
                ("triangle", "2*sqrt(3)", "sqrt(3)", "1", None), ("square", "2", "1", "1", None),
                ("pentagon", "2*sqrt(10-2*sqrt(5))/(1+sqrt(5))", "0", "0", None),  # 2 tan 36
                ("hexagon", "2/sqrt(3)", "0", "0", None), ("octagon", "2*sqrt(2)-2", "0", "0", None),
                ("semicircle", "2", "0", "1", None), ("quarter-circle", "1+sqrt(2)", "1", "1", "Q(sqrt2)"),
                ("tan", "2+sqrt(2)", "1", "1", "Q(sqrt2)"), ("domino", "2", "3/2", "1", None),
                ("heptagon", "2*sin(pi/7)/cos(pi/7)", "0", "0", None),
                ("l-tromino", "1+sqrt(2)/2", "1", "1", "Q(sqrt2)"),  # against the inner corner
                ("t-tetromino", "8/5", "0", "-1/5", None),  # its top and two inner corners (3, 4, 5)
                ("x-pentomino", "sqrt(2)", "0", "0", "Q(sqrt2)")):  # against the four of them
            self.tight("circle", container, side, [{"x": x, "y": y}], field)

    def test_two_discs(self):
        self.tight("circle", "circle", "2", [{"x": "-1", "y": "0"}, {"x": "1", "y": "0"}])
        diagonal = [{"x": "1", "y": "1"}, {"x": "1+sqrt(2)", "y": "1+sqrt(2)"}]
        self.tight("circle", "square", "2+sqrt(2)", diagonal, "Q(sqrt2)")
        diagonal[1]["x"] += "-" + TINY
        self.assertEqual(check("circle", "square", "2+sqrt(2)", diagonal, "Q(sqrt2)").errors, ["pieces 1 and 2 overlap"])

    def test_one_polygon_in_a_circle(self):
        zero = {"x": "0", "y": "0"}
        for piece, side, field in (("triangle", "1/sqrt(3)", None), ("square", "sqrt(2)/2", "Q(sqrt2)"),
                                   ("pentagon", "2/sqrt(10-2*sqrt(5))", None), ("hexagon", "1", None),
                                   ("heptagon", "1/(2*sin(pi/7))", None)):
            self.tight(piece, "circle", side, [zero], field)
        self.tight("tan", "circle", "sqrt(2)/2", [zero], "Q(sqrt2)")
        self.assertEqual(check("x-pentomino", "circle", "sqrt(10)/2", [zero]).errors, [])  # read by its square
        self.assertFalse(check("x-pentomino", "circle", "1.58113883008418966599944677221635926685977756966260", [zero]).valid)

    def test_halves_and_quarters_of_a_disc(self):
        zero, up, right = {"x": "0", "y": "0"}, {"x": "0", "y": "0", "quarter": 1}, {"x": "0", "y": "0", "quarter": 3}
        self.tight("quarter-circle", "semicircle", "1", [zero, up])
        self.tight("semicircle", "circle", "1", [zero, dict(zero, quarter=2)])
        self.tight("quarter-circle", "circle", "1", [dict(zero, quarter=q) for q in range(4)])
        self.tight("quarter-circle", "square", "1", [zero])
        self.tight("quarter-circle", "circle", "sqrt(2)/2", [{"x": "-1/2", "y": "-1/2"}], "Q(sqrt2)")  # on its three corners
        self.tight("quarter-circle", "tan", "sqrt(2)", [zero], "Q(sqrt2)")  # on the middle of the arc
        self.tight("semicircle", "square", "1+sqrt(2)/2", [{"x": "sqrt(2)/2", "y": "sqrt(2)/2", "turn": "1-sqrt(2)"}], "Q(sqrt2)")
        self.tight("semicircle", "domino", "1", [{"x": "1", "y": "0"}])
        self.tight("semicircle", "triangle", "4/sqrt(3)", [{"x": "2/sqrt(3)", "y": "0"}])  # the arc on two sides
        self.assertEqual(check("square", "semicircle", "sqrt(5)/2", [{"x": "0", "y": "1/2"}]).errors, [])  # read by its square
        self.assertFalse(check("square", "semicircle", "sqrt(5)/2", [{"x": "0", "y": "1/2-" + TINY}]).valid)  # under the straight side
        self.assertFalse(check("square", "semicircle", "1.11803398874989484820458683436563811772030917980576", [{"x": "0", "y": "1/2"}]).valid)
        # One beside the other, then 1e-40 nearer: straight sides, arcs, an arc on a side, an end of a side on an arc.
        for piece, a, b, axis in (("semicircle", zero, dict(zero, quarter=2), "y"), ("semicircle", right, {"x": "2", "y": "0", "quarter": 1}, "x"),
                                  ("semicircle", {"x": "0", "y": "0", "quarter": 2}, {"x": "0", "y": "-1", "quarter": 2}, "y"),
                                  ("quarter-circle", zero, {"x": "4/5", "y": "3/5"}, "x"), ("quarter-circle", zero, {"x": "3/5", "y": "4/5"}, "y")):
            sign = "+" if (b["x"], b["y"], b.get("quarter")) in (("0", "0", 2), ("0", "-1", 2)) else "-"
            places = [dict(p, x="9+(%s)" % p["x"], y="9+(%s)" % p["y"]) for p in (a, b)]
            self.assertEqual(check(piece, "square", "20", places).errors, [], (piece, a, b))
            places[1][axis] += sign + TINY
            self.assertEqual(check(piece, "square", "20", places).errors, ["pieces 1 and 2 overlap"], (piece, a, b))

    def test_free_containers(self):
        zero, two = {"x": "0", "y": "0"}, [{"x": "-1", "y": "0"}, {"x": "1", "y": "0"}]
        for piece, value, lengths, placements, field in (
                ("circle", "1", {"axis": "1"}, [zero], "Q"),  # it is the circle
                ("circle", "3*sqrt(3)/2", {"axis": "3/sqrt(2)"}, two, "Q(sqrt3)"),  # each circle at two points; the half axes are read by their squares
                ("circle", "2*sqrt(2)", {"axis": "2"}, [{"x": "1", "y": "0"}], "Q(sqrt2)"),  # as round as the ellipse, at its end
                ("square", "1", {"axis": "1/sqrt(2)*2"}, [dict(zero, x="1/2"), dict(zero, x="-1/2")], "Q(sqrt2)"),
                ("semicircle", "1", {"axis": "1"}, [zero, dict(zero, quarter=2)], "Q")):
            good, bad = (check(piece, "any-ellipse", v, placements, field, **lengths) for v in (value, "(%s)-%s" % (value, TINY)))
            self.assertEqual(good.errors, [], (piece, value))
            self.assertIn("is not inside the container", " ".join(bad.errors), (piece, value))
        side = {"base": "2+2*sqrt(2)", "foot": "0"}
        for piece, value, lengths, placements, field in (
                ("tan", "1/2", {"base": "1", "foot": "0"}, [{"x": "1/2", "y": "1/2"}], "Q"),
                ("circle", "6+4*sqrt(2)", side, [{"x": "1", "y": "1+sqrt(2)"}, {"x": "1+sqrt(2)", "y": "1"}], "Q(sqrt2)"),
                ("square", "9/4", {"base": "3", "foot": "3/4"}, [{"x": "1", "y": "1/2"}], "Q")):
            good, bad = (check(piece, "any-triangle", v, placements, field, **lengths) for v in (value, "(%s)-%s" % (value, TINY)))
            self.assertEqual(good.errors == [], True, (piece, value, good.errors))
            if piece != "square":
                self.assertIn("is not inside the container", " ".join(bad.errors), (piece, value))
        for lengths, error in (({}, "axis"), ({"axis": "0"}, "axis must be positive"), ({"axis": "1", "base": "1"}, "base"), ({"axis": "1", "unit": "2"}, "unit")):
            self.assertIn(error, " ".join(check("circle", "any-ellipse", "1", [zero], "Q", **lengths).errors), lengths)
        self.assertIn("axis", " ".join(check("circle", "circle", "1", [zero], "Q", axis="1").errors))

    def test_when_a_polynomial_goes_below_0(self):
        some, field, seen = random.Random(3), FIELDS["Q(sqrt2)"], set()
        for _ in range(400):
            roots = [Fraction(some.randint(-2, 6), 4) for _ in range(some.randint(0, 4))]
            sign, poly = some.choice((1, -1)), [Fraction(1)]
            for root in roots:
                poly = [a - root * b for a, b in zip([0, *poly], [*poly, 0])]
            # It changes sign at these roots only: each of them is one of these numbers.
            expected = all(sign * prod(Fraction(k, 16) - root for root in roots) >= 0 for k in range(17))
            seen.add(expected)
            self.assertEqual(never_negative([field(sign * c) for c in poly]), expected, (roots, sign))
        self.assertEqual(seen, {True, False})

    def test_the_inner_corner_of_the_l(self):
        # Two dominoes, one in each arm; and a square turned by 45 degrees whose side leans on the inner corner.
        self.assertEqual(check("domino", "l-tromino", "1", [{"x": "1", "y": "1/2"}]).errors, [])
        self.assertFalse(check("domino", "l-tromino", "1", [{"x": "1", "y": "1/2+" + TINY}]).valid)
        self.assertFalse(check("square", "l-tromino", "1", [{"x": "1", "y": "1"}]).valid)
        self.assertFalse(check("square", "l-tromino", "2", [{"x": "3", "y": "3"}]).valid)  # in the missing square
        leaning = {"turn": "sqrt(2)-1", "x": "2-sqrt(2)/4", "y": "2-sqrt(2)/4"}
        self.assertEqual(check("square", "l-tromino", "2", [leaning], "Q(sqrt2)").errors, [])
        self.assertFalse(check("square", "l-tromino", "2", [dict(leaning, y=leaning["y"] + "+" + TINY)], "Q(sqrt2)").valid)

    def test_a_disc_on_each_side_of_the_notch(self):
        # Over its left side, over its bottom side, at its corner, then in it.
        for x, y, good in (("1", "3", True), ("3", "1", True), ("1+" + TINY, "3", False), ("3", "1+" + TINY, False),
                           ("7/5", "6/5", True), ("7/5", "6/5+" + TINY, False), ("3", "3", False)):
            self.assertEqual(check("circle", "l-tromino", "2", [{"x": x, "y": y}]).valid, good, (x, y))

    def test_the_four_notches_of_the_cross(self):
        # Five squares fill it; one that goes into a notch, even barely, is refused.
        five = [{"x": x, "y": y} for x, y in (("0", "0"), ("1", "0"), ("-1", "0"), ("0", "1"), ("0", "-1"))]
        self.tight("square", "x-pentomino", "1", five)
        for a, b in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            x, y = "%d*" % a, "%d*" % b
            self.assertFalse(check("square", "x-pentomino", "1", [{"x": x + "1", "y": y + "1"}]).valid)
            self.assertEqual(check("square", "x-pentomino", "2", [{"x": x + "1/2", "y": y + "5/2"}]).errors, [])
            for px, py in ((x + "(1/2+" + TINY + ")", y + "5/2"), (x + "5/2", y + "(1/2+" + TINY + ")")):
                self.assertFalse(check("square", "x-pentomino", "2", [{"x": px, "y": py}]).valid)
            # A disc at the inner corner (1, 1) of the cross of side 2, at the distance 1 (3, 4, 5).
            self.assertTrue(check("circle", "x-pentomino", "2", [{"x": x + "2/5", "y": y + "1/5"}]).valid)
            self.assertFalse(check("circle", "x-pentomino", "2", [{"x": x + "2/5", "y": y + "(1/5+" + TINY + ")"}]).valid)

    def test_the_two_notches_of_the_t(self):
        # Four squares fill it, and the place of the fifth square of the cross is outside.
        self.tight("square", "t-tetromino", "1", [{"x": x, "y": y} for x, y in (("0", "0"), ("1", "0"), ("-1", "0"), ("0", "-1"))])
        for x, y, good in (("0", "1", False), ("1", "-1", False), ("-1", "-1", False), ("0", TINY, False), ("0", "-" + TINY, True),
                           ("1", "-" + TINY, False), (TINY, "-1", False), ("0", "-1-" + TINY, False)):
            self.assertEqual(check("square", "t-tetromino", "1", [{"x": x, "y": y}]).valid, good, (x, y))
        # Two T's, one upside down, the stem of each beside the bar of the other.
        pair = [{"x": "3/2", "y": "3/2"}, {"x": "7/2", "y": "1/2", "quarter": 2}]
        self.tight("t-tetromino", "square", "5", pair)
        self.assertEqual(check("t-tetromino", "square", "5", [pair[0], dict(pair[1], x="7/2-" + TINY)]).errors, ["pieces 1 and 2 overlap"])

    def test_two_crosses(self):
        # Nested: the arm of one in the corner of the other.
        pair = [{"x": "3/2", "y": "3/2"}, {"x": "5/2", "y": "7/2"}]
        self.tight("x-pentomino", "square", "5", pair)
        for moved in ({"x": "5/2-" + TINY, "y": "7/2"}, {"x": "5/2", "y": "7/2-" + TINY}):
            self.assertEqual(check("x-pentomino", "square", "5", [pair[0], moved]).errors, ["pieces 1 and 2 overlap"])

    def test_shapes_side_by_side(self):
        # Hexagons share their upper side, octagons their right side.
        for piece, dx, dy in (("hexagon", "0", "sqrt(3)"), ("octagon", "1+sqrt(2)", "0"), ("circle", "8/5", "6/5")):
            pair = [{"x": "9", "y": "9"}, {"x": "9+" + dx, "y": "9+" + dy}]
            self.assertEqual(check(piece, "square", "20", pair).errors, [], piece)
            for p in (dict(pair[1], x=pair[1]["x"] + "-" + TINY), dict(pair[1], y=pair[1]["y"] + "-" + TINY)):
                apart = piece == "hexagon" and "-" not in p["y"] or piece == "octagon" and "-" not in p["x"]
                self.assertEqual(check(piece, "square", "20", [pair[0], p]).valid, apart, piece)

    def test_turns_do_not_change_a_disc(self):
        for turn in ({}, {"turn": "1/3"}, {"quarter": 3}):
            self.assertTrue(check("circle", "square", "2", [dict(x="1", y="1", **turn)]).valid)

    def test_the_field_must_hold_the_roots_of_both_shapes(self):
        for piece, container, field, root in (("hexagon", "square", "Q", 3), ("square", "octagon", "Q(sqrt3)", 2),
                                              ("pentagon", "octagon", "Q(sin72)", 2), ("triangle", "pentagon", "Q(sqrt3)", 5),
                                              ("octagon", "heptagon", "Q(sin(pi/7))", 2)):
            self.assertIn("needs sqrt(%d)" % root, check(piece, container, "9", [{"x": "1", "y": "1"}], field).errors[0])
        for piece, container in (("heptagon", "square"), ("square", "heptagon")):
            self.assertIn("needs sin(pi/7)", check(piece, container, "9", [{"x": "1", "y": "1"}], "Q(sin72)").errors[0])


# ----------------------------------------------------------------------------
# A second computation, in floating point


def ring(k, first=0.0):
    r = 1 / (2 * sin(pi / k))
    return [(r * cos(first + 2 * pi * i / k), r * sin(first + 2 * pi * i / k)) for i in range(k)]


def sector(parts):
    """A quarter of a disc, or two: the straight pieces of the arc are at most 0.0022 inside of it."""
    return [(cos(pi / 24 * k), sin(pi / 24 * k)) for k in range(12 * parts + 1)] + [(0, 0)] * (parts == 1)


CONVEX = {"semicircle": [sector(2)], "quarter-circle": [sector(1)], "triangle": [ring(3)], "square": [ring(4, pi / 4)], "pentagon": [ring(5)], "hexagon": [ring(6)], "octagon": [ring(8, pi / 8)],
          "heptagon": [ring(7)], "x-pentomino": [[(-1.5, -.5), (1.5, -.5), (1.5, .5), (-1.5, .5)], [(-.5, -1.5), (.5, -1.5), (.5, 1.5), (-.5, 1.5)]],
          "t-tetromino": [[(-1.5, -.5), (1.5, -.5), (1.5, .5), (-1.5, .5)], [(-.5, -1.5), (.5, -1.5), (.5, .5), (-.5, .5)]],
          "tan": [[(-.5, -.5), (.5, -.5), (-.5, .5)]], "domino": [[(-1, -.5), (1, -.5), (1, .5), (-1, .5)]],
          "l-tromino": [[(-1, -1), (1, -1), (1, 0), (-1, 0)], [(-1, -1), (0, -1), (0, 1), (-1, 1)]]}
FRAME = {"semicircle": [sector(2)], "quarter-circle": [sector(1)], "heptagon": [ring(7, pi / 2)], "x-pentomino": CONVEX["x-pentomino"], "t-tetromino": CONVEX["t-tetromino"], "triangle": [[(0, 0), (1, 0), (.5, sqrt(3) / 2)]], "square": [[(0, 0), (1, 0), (1, 1), (0, 1)]],
         "pentagon": [ring(5, pi / 2)], "hexagon": [ring(6)], "octagon": [ring(8, pi / 8)], "tan": [[(0, 0), (1, 0), (0, 1)]],
         "domino": [[(0, 0), (2, 0), (2, 1), (0, 1)]], "l-tromino": [[(0, 0), (2, 0), (2, 1), (0, 1)], [(0, 0), (1, 0), (1, 2), (0, 2)]]}


def depth_in(p, polygons):
    """How deep p is in the union of convex polygons (negative outside), up to their common sides."""
    best = -9e9
    for poly in polygons:
        d = 9e9
        for (ax, ay), (bx, by) in zip(poly, poly[1:] + poly[:1]):
            d = min(d, ((bx - ax) * (p[1] - ay) - (by - ay) * (p[0] - ax)) / hypot(bx - ax, by - ay))
        best = max(best, d)
    return best


def boundary(piece, x, y, angle, per_edge):
    if piece == "circle":
        k = 8 * per_edge
        return [(x + cos(2 * pi * i / k), y + sin(2 * pi * i / k)) for i in range(k)]
    out = []
    for poly in placed(piece, x, y, angle):
        for (ax, ay), (bx, by) in zip(poly, poly[1:] + poly[:1]):
            out += [(ax + (bx - ax) * i / per_edge, ay + (by - ay) * i / per_edge) for i in range(per_edge)]
    return out


def placed(piece, x, y, angle):
    c, s = cos(angle), sin(angle)
    return [[(x + c * u - s * v, y + s * u + c * v) for u, v in poly] for poly in CONVEX[piece]]


class SecondOpinion(unittest.TestCase):
    CLEAR = 0.06  # closer than this to a contact, the samples do not decide

    def setUp(self):
        self.random = random.Random(20261222)

    def pose(self, lo, hi):
        r = self.random
        p = {"x": "%.3f" % r.uniform(lo, hi), "y": "%.3f" % r.uniform(lo, hi), "turn": "%.3f" % r.uniform(-1, 1), "quarter": r.randrange(4)}
        return p, (float(p["x"]), float(p["y"]), p["quarter"] * pi / 2 + 2 * atan(float(p["turn"])))

    def test_one_piece_in_each_container(self):
        for piece in SHAPES:
            for container in SHAPES:
                seen = {True: 0, False: 0}
                while min(seen.values()) < 5:
                    size = self.random.choice((5, 6))
                    p, pose = self.pose(*((0, 2 * size) if container in ("domino", "l-tromino") else (0, size) if (0, 0) in FRAME.get(container, [[]])[0]
                                          else (-1.2 * size, 1.2 * size)))
                    points = boundary(piece, *pose, 12)
                    if container == "circle":
                        depth = min(size - hypot(*q) for q in points)
                    else:
                        depth = min(depth_in(q, [[(size * u, size * v) for u, v in poly] for poly in FRAME[container]]) for q in points)
                    if abs(depth) < self.CLEAR or seen[depth > 0] >= 5:
                        continue
                    seen[depth > 0] += 1
                    self.assertEqual(check(piece, container, str(size), [p]).valid, depth > 0, (piece, container, size, p, depth))

    def test_one_piece_in_each_free_container(self):
        for piece in SHAPES:
            for container in FREE:
                seen = {True: 0, False: 0}
                while min(seen.values()) < 5:
                    if container == "any-ellipse":
                        a, b = (self.random.choice((3, 4, 7)) for _ in range(2))
                        value, lengths = a * b, {"axis": str(a)}
                        # A circle with a hundred sides.
                        frame = [(a * cos(pi * k / 50), b * sin(pi * k / 50)) for k in range(100)]
                    else:
                        base, foot, height = self.random.choice((5, 9)), self.random.choice((-3, 1, 4, 12)), self.random.choice((4, 8))
                        value, lengths = Fraction(base * height, 2), {"base": str(base), "foot": str(foot)}
                        frame = [(0, 0), (base, 0), (foot, height)]
                    xs, ys = zip(*frame)
                    p, _pose = self.pose(0, 1)
                    p.update(x="%.3f" % self.random.uniform(min(xs), max(xs)), y="%.3f" % self.random.uniform(min(ys), max(ys)))
                    pose = float(p["x"]), float(p["y"]), p["quarter"] * pi / 2 + 2 * atan(float(p["turn"]))
                    depth = min(depth_in(q, [frame]) for q in boundary(piece, *pose, 12))
                    if abs(depth) < self.CLEAR or seen[depth > 0] >= 5:
                        continue
                    seen[depth > 0] += 1
                    self.assertEqual(check(piece, container, str(value), [p], **lengths).valid, depth > 0, (piece, container, value, lengths, p, depth))

    def test_two_pieces(self):
        for piece in SHAPES:
            seen = {True: 0, False: 0}
            while min(seen.values()) < 12:
                (p, a), (q, b) = self.pose(4, 7), self.pose(4, 7)
                if piece == "circle":
                    gap = hypot(a[0] - b[0], a[1] - b[1]) - 2
                else:
                    # The deepest point of one piece in the other, from its boundary to its middle.
                    gap = -max(depth_in(m, placed(piece, *other)) for one, other in ((a, b), (b, a)) for m in self.inner(piece, *one))
                if abs(gap) < self.CLEAR or seen[gap > 0] >= 12:
                    continue
                seen[gap > 0] += 1
                r = check(piece, "square", "12", [p, q])
                self.assertEqual(r.errors, [] if gap > 0 else ["pieces 1 and 2 overlap"], (piece, p, q, gap))

    @staticmethod
    def inner(piece, x, y, angle):
        out = []
        for poly in placed(piece, x, y, angle):
            cx, cy = sum(v[0] for v in poly) / len(poly), sum(v[1] for v in poly) / len(poly)
            for (ax, ay), (bx, by) in zip(poly, poly[1:] + poly[:1]):
                for i in range(12):
                    ex, ey = ax + (bx - ax) * i / 12, ay + (by - ay) * i / 12
                    out += [(ex + (cx - ex) * k, ey + (cy - ey) * k) for k in (0, .25, .5, 1)]
        return out


class IntegerBounds(unittest.TestCase):
    def test_bounds_never_change_a_sign(self):
        """turn, which looks at integer bounds first, against the exact cross product,
        on points in line, 1e-40 off the line, or anywhere."""
        r = random.Random(7)
        for name, field in FIELDS.items():
            seen = set()
            for _ in range(150):
                a, b = ([field([Fraction(r.randint(-99, 99), r.randint(1, 99)) for _ in range(field.degree)]) for _ in "xy"] for _ in "ab")
                t = Fraction(r.randint(-300, 300), 100)
                c = [a[k] + t * (b[k] - a[k]) + r.choice((0, 0, 1, -1, 10 ** 38)) * Fraction(TINY) for k in (0, 1)]
                sign = cross(a, b, c).sign()
                seen.add(sign)
                self.assertEqual(turn(a, b, c), sign, name)
                lo, hi = c[0].bounds()
                self.assertTrue(lo <= c[0] * 2 ** 64 <= hi and hi - lo < 10 ** 6, name)
            self.assertEqual(seen, {-1, 0, 1}, name)


class Fields(unittest.TestCase):
    def test_minimal_polynomials_are_irreducible(self):
        """A factor would be a monic integer polynomial whose roots are some of the
        roots (all real): no smaller set of roots has an integer sum and product and
        integer elementary functions."""
        for name, roots in (("Q(sqrt2,sin72)", [2 * cos(radians(9 * k)) for k in range(1, 40, 2) if k % 5 and k < 20]),
                            ("Q(sqrt3,sin72)", [2 * cos(radians(6 * k)) for k in range(1, 30) if k % 2 and k % 3 and k % 5])):
            field = FIELDS[name]
            self.assertEqual(field.degree, 8)
            self.assertEqual(len(roots), 8)
            self.assertEqual([round(c) for c in self.coefficients(roots)], [int(c) for c in field.minpoly])
            self.assertEqual({c.denominator for c in field.minpoly}, {1})
            for size in range(1, 5):
                for some in combinations(roots, size):
                    self.assertTrue(any(abs(c - round(c)) > 1e-6 for c in self.coefficients(some)), (name, some))

    def test_the_fields_of_the_heptagon(self):
        """2 cos(pi/m) is an algebraic integer whose conjugates are the 2 cos(k pi/m), k prime
        to 2m (the cyclotomic polynomials are irreducible): its minimal polynomial has these roots."""
        for name, m, degree in (("Q(sin(pi/7))", 14, 6), ("Q(sqrt2,sin(pi/7))", 28, 12), ("Q(sqrt3,sin(pi/7))", 42, 12), ("Q(sin72,sin(pi/7))", 70, 24)):
            field = FIELDS[name]
            roots = [2 * cos(k * pi / m) for k in range(1, m) if gcd(k, 2 * m) == 1]
            self.assertEqual((field.degree, len(roots)), (degree, degree))
            for exact, near in zip(field.minpoly, self.coefficients(roots)):
                self.assertEqual(exact.denominator, 1)
                self.assertAlmostEqual(int(exact), near, 6, name)
            s, c = (evaluate(f + "(pi/7)", field) for f in ("sin", "cos"))
            self.assertAlmostEqual(float(s), sin(pi / 7), 14)
            self.assertAlmostEqual(float(c), cos(pi / 7), 14)
            self.assertEqual(s * s + c * c, field(1))
            self.assertEqual(8 * c * c * c - 4 * c * c - 4 * c + 1, field(0))  # of cos(pi/7), cos(3 pi/7) and cos(5 pi/7)

    @staticmethod
    def coefficients(roots):
        p = [1.0]
        for r in roots:
            p = [(p[i - 1] if i else 0) - r * (p[i] if i < len(p) else 0) for i in range(len(p) + 1)]
        return p

    def test_the_roots_they_hold(self):
        for name, values in (("Q(sqrt2,sin72)", {"sqrt(2)": sqrt(2), "sqrt(5)": sqrt(5), "sqrt(10)": sqrt(10), "sqrt(5+sqrt(5))": sqrt(5 + sqrt(5)),
                                                 "sqrt(20-4*sqrt(5))": sqrt(20 - 4 * sqrt(5))}),
                             ("Q(sqrt3,sin72)", {"sqrt(3)": sqrt(3), "sqrt(15)": sqrt(15), "sqrt(1-2*sqrt(5)/5)": tan(radians(18)),
                                                 "sqrt(30+6*sqrt(5))": sqrt(30 + 6 * sqrt(5))}),
                             ("Q(sin(pi/7))", {"sqrt(7)": sqrt(7), "1/(2*sin(pi/7))": 1 / (2 * sin(pi / 7))}),
                             ("Q(sqrt2,sin(pi/7))", {"sqrt(2)": sqrt(2), "sqrt(7)": sqrt(7), "sqrt(14)": sqrt(14)}),
                             ("Q(sqrt3,sin(pi/7))", {"sqrt(3)": sqrt(3), "sqrt(7)": sqrt(7), "sqrt(21)": sqrt(21)}),
                             ("Q(sin72,sin(pi/7))", {"sqrt(5)": sqrt(5), "sqrt(7)": sqrt(7), "sqrt(35)": sqrt(35), "sqrt(10+2*sqrt(5))": sqrt(10 + 2 * sqrt(5)),
                                                     "sqrt(10-2*sqrt(5))": sqrt(10 - 2 * sqrt(5))})):
            for text, value in values.items():
                x = evaluate(text, FIELDS[name])
                self.assertAlmostEqual(float(x), value, 12, text)


if __name__ == "__main__":
    unittest.main()
