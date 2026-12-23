"""The packing check: valid packings pass, and any overlap or overflow, however
small, is refused. Coordinates such as "1e-12" are written as exact decimals."""

import json
import os
import unittest
from fractions import Fraction

from packing_verify.verify import check_certificate

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EPS = "0.000000000001"  # 1e-12
TINY = "0." + "0" * 39 + "1"  # 1e-40


def case(piece, container, n):
    return {"piece": piece, "container": container, "n": n}


def cert(placements, side, field="Q", unit="1"):
    return {"field": field, "unit": unit, "side": side, "placements": placements}


def load_record(family, n):
    with open(os.path.join(ROOT, "data", "records", family, "%d.json" % n), encoding="utf-8") as f:
        return json.load(f)


class Squares(unittest.TestCase):
    def test_two_squares_touching(self):
        r = check_certificate(case("square", "square", 2), cert([{"x": "1/2", "y": "1/2"}, {"x": "3/2", "y": "1/2"}], "2"))
        self.assertTrue(r.valid, r.errors)

    def test_overlap_of_1e12_is_refused(self):
        r = check_certificate(case("square", "square", 2), cert([{"x": "1/2", "y": "1/2"}, {"x": "3/2-" + EPS, "y": "1/2"}], "2"))
        self.assertFalse(r.valid)
        self.assertIn("overlap", r.errors[0])

    def test_overlap_of_1e40_is_refused(self):
        r = check_certificate(case("square", "square", 2), cert([{"x": "1/2", "y": "1/2"}, {"x": "3/2-" + TINY, "y": "1/2"}], "2"))
        self.assertFalse(r.valid)

    def test_overflow_of_1e12_is_refused(self):
        r = check_certificate(case("square", "square", 1), cert([{"x": "1/2-" + EPS, "y": "1/2"}], "1"))
        self.assertFalse(r.valid)
        self.assertIn("not inside", r.errors[0])
        r = check_certificate(case("square", "square", 1), cert([{"x": "1/2", "y": "1/2"}], "1-" + EPS))
        self.assertFalse(r.valid)

    def test_partial_overlap_in_every_direction(self):
        for dx, dy in ((0, 1), (1, 0), (0, -1), (-1, 0), (1, 1), (1, -1)):
            p = [{"x": "1", "y": "1"}, {"x": "1+(%d)/2" % dx, "y": "1+(%d)/2" % dy}]
            self.assertIn("pieces 1 and 2 overlap", check_certificate(case("square", "square", 2), cert(p, "2")).errors)
            p[1] = {"x": "1+(%d)" % dx, "y": "1+(%d)" % dy}
            self.assertEqual(check_certificate(case("square", "square", 2), cert(p, "5/2")).errors,
                             [] if dx >= 0 and dy >= 0 else ["piece 2 is not inside the container"])

    def test_every_pair_is_compared(self):
        p = [{"x": "%d.5" % (i % 8), "y": "%d.5" % (i // 8)} for i in range(60)]
        self.assertTrue(check_certificate(case("square", "square", 60), cert(p, "8")).valid)
        self.assertEqual(check_certificate(case("square", "square", 60), cert(p[:-1] + p[:1], "8")).errors, ["pieces 1 and 60 overlap"])

    def test_rotation_by_a_tiny_turn_is_refused(self):
        # A unit square in a unit square, turned by about 2e-12 radians, sticks out.
        r = check_certificate(case("square", "square", 1), cert([{"x": "1/2", "y": "1/2", "turn": EPS}], "1"))
        self.assertFalse(r.valid)

    def test_rational_rotation(self):
        # turn 1/3: cos = 4/5, sin = 3/5. The turned unit square has a 7/5 x 7/5 bounding box.
        p = [{"x": "7/10", "y": "7/10", "turn": "1/3"}]
        self.assertTrue(check_certificate(case("square", "square", 1), cert(p, "7/5")).valid)
        self.assertFalse(check_certificate(case("square", "square", 1), cert(p, "7/5-" + TINY)).valid)

    def test_45_degrees_needs_sqrt2(self):
        p = [{"x": "sqrt(2)/2", "y": "sqrt(2)/2", "turn": "sqrt(2)-1"}]  # tan(22.5 deg)
        self.assertTrue(check_certificate(case("square", "square", 1), cert(p, "sqrt(2)", "Q(sqrt2)")).valid)
        r = check_certificate(case("square", "square", 1), cert(p, "sqrt(2)"))
        self.assertFalse(r.valid)
        self.assertIn("not in the field", r.errors[0])

    def test_quarter_turns(self):
        dominos = [{"x": "1", "y": "1/2"}, {"x": "1", "y": "3/2", "quarter": 2}]
        self.assertTrue(check_certificate(case("domino", "square", 2), cert(dominos, "2")).valid)
        dominos[1]["quarter"] = 1
        self.assertFalse(check_certificate(case("domino", "square", 2), cert(dominos, "2")).valid)


class LTrominoes(unittest.TestCase):
    def test_square_in_the_notch_is_not_an_overlap(self):
        # Two L's forming a 2 x 3 rectangle: the second fills the first one's notch.
        p = [{"x": "1", "y": "1"}, {"x": "2", "y": "1", "quarter": 2}]
        self.assertTrue(check_certificate(case("l-tromino", "square", 2), cert(p, "3")).valid)

    def test_l_shifted_into_the_notch_by_1e12(self):
        p = [{"x": "1", "y": "1"}, {"x": "2-" + EPS, "y": "1", "quarter": 2}]
        self.assertFalse(check_certificate(case("l-tromino", "square", 2), cert(p, "3")).valid)

    def test_l_must_not_cover_the_notch_corner(self):
        # Two L's whose bounding boxes coincide but turned 180 degrees: they fill a 2 x 2
        # box with 6 cells, so they overlap.
        p = [{"x": "1", "y": "1"}, {"x": "1", "y": "1", "quarter": 2}]
        self.assertFalse(check_certificate(case("l-tromino", "square", 2), cert(p, "2")).valid)


    def test_every_pair_of_positions_on_a_grid(self):
        missing = [(1, 1), (0, 1), (0, 0), (1, 0)]  # the cell of its 2 x 2 box that an L leaves, by quarter turns

        def cells(x, y, quarter):
            return {(x + i, y + j) for i in (0, 1) for j in (0, 1)} - {(x + missing[quarter][0], y + missing[quarter][1])}

        for x in range(3):
            for y in range(3):
                for q1 in range(4):
                    for q2 in range(4):
                        p = [{"x": "2", "y": "2", "quarter": q1}, {"x": "%d" % (x + 1), "y": "%d" % (y + 1), "quarter": q2}]
                        r = check_certificate(case("l-tromino", "square", 2), cert(p, "4"))
                        self.assertEqual(r.valid, not cells(1, 1, q1) & cells(x, y, q2), (x, y, q1, q2, r.errors))


class IrrationalPieces(unittest.TestCase):
    def test_triangles_touching_along_a_slanted_side(self):
        # An up triangle and a down one sharing a side: exact contact in Q(sqrt3).
        r3 = "sqrt(3)"
        p = [
            {"x": "1/2", "y": r3 + "/6", "quarter": 1},          # vertex up
            {"x": "1", "y": r3 + "/3", "quarter": 3},            # vertex down, to its right
        ]
        r = check_certificate(case("triangle", "square", 2), cert(p, "3/2", "Q(sqrt3)"))
        self.assertTrue(r.valid, r.errors)
        p[1]["x"] = "1-" + EPS
        self.assertFalse(check_certificate(case("triangle", "square", 2), cert(p, "3/2", "Q(sqrt3)")).valid)

    def test_triangle_needs_sqrt3(self):
        p = [{"x": "1/2", "y": "1/2"}]
        r = check_certificate(case("triangle", "square", 1), cert(p, "1"))
        self.assertFalse(r.valid)
        self.assertIn("sqrt(3)", r.errors[0])

    def test_squares_in_triangle_exact_and_shrunk(self):
        rec = load_record("squintri", 7)
        c = dict(rec["best"]["certificate"])
        self.assertTrue(check_certificate(rec["case"], c).valid)
        c["side"] = "(" + c["side"] + ")-" + TINY
        self.assertFalse(check_certificate(rec["case"], c).valid)

    def test_two_pentagons_side_to_side(self):
        # Rest pentagon has a vertical side on its left at x = -R cos 36 = -(1+sqrt5)/(4 * 2 sin 36).
        # Its mirror image (turned half a turn) placed so that the two vertical sides coincide.
        f = "Q(sin72)"
        apothem = "(sqrt(5)+1)/4/(2*sqrt(5)/sqrt(10+2*sqrt(5)))"  # R cos 36
        p = [{"x": "3", "y": "2"}, {"x": "3-2*" + apothem, "y": "2", "quarter": 2}]
        self.assertTrue(check_certificate(case("pentagon", "square", 2), cert(p, "4", f)).valid)
        p[1]["x"] = "3-2*" + apothem + "+" + TINY
        self.assertFalse(check_certificate(case("pentagon", "square", 2), cert(p, "4", f)).valid)


class PublishedCertificates(unittest.TestCase):
    """Every certificate of the data, and the same certificate made a little worse.

    The exact certificates are tight: a change of 1e-12 breaks them. Certificates
    with coordinates rounded to nine decimals (MinMax Arena) keep a slack of about
    1e-9, so they are made worse by 1e-7 instead."""

    EXACT = [("squintri", 7), ("dominsqu", 8), ("linsqu", 12),
             ("taninsqu", 8), ("triinsqu", 7)]
    ROUNDED = [("dominsqu", 26), ("dominsqu", 27), ("linsqu", 23),
               ("triinsqu", 25), ("peninsqu", 5)]

    def worse(self, files, eps):
        for fam, n in files:
            rec = load_record(fam, n)
            base = rec["best"]["certificate"]
            shrunk = dict(base, side="(" + base["side"] + ")*(1-" + eps + ")")
            grown = dict(base, unit="(" + base.get("unit", "1") + ")*(1+" + eps + ")")
            moved = dict(base, placements=[dict(p, x="(" + p["x"] + ")-" + eps) for p in base["placements"]])
            for label, c in (("container shrunk", shrunk), ("pieces grown", grown), ("all moved left", moved)):
                self.assertFalse(check_certificate(rec["case"], c).valid, (fam, n, label, eps))

    def test_valid_as_published(self):
        for fam, n in self.EXACT + self.ROUNDED:
            rec = load_record(fam, n)
            r = check_certificate(rec["case"], rec["best"]["certificate"])
            self.assertTrue(r.valid, (fam, n, r.errors))

    def test_exact_certificates_break_at_1e12(self):
        self.worse(self.EXACT, EPS)

    def test_rounded_certificates_break_at_1e7(self):
        self.worse(self.ROUNDED, "0.0000001")


class Malformed(unittest.TestCase):
    def test_wrong_count(self):
        r = check_certificate(case("square", "square", 2), cert([{"x": "1/2", "y": "1/2"}], "2"))
        self.assertFalse(r.valid)

    def test_numbers_must_be_strings(self):
        r = check_certificate(case("square", "square", 1), cert([{"x": 0.5, "y": "1/2"}], "1"))
        self.assertFalse(r.valid)

    def test_bad_quarter_and_keys(self):
        self.assertFalse(check_certificate(case("square", "square", 1), cert([{"x": "1/2", "y": "1/2", "quarter": 4}], "1")).valid)
        self.assertFalse(check_certificate(case("square", "square", 1), cert([{"x": "1/2", "y": "1/2", "angle": "0"}], "1")).valid)
        self.assertFalse(check_certificate(case("square", "square", 1), cert([{"x": "1/2", "y": "1/2"}], "-1")).valid)
        self.assertFalse(check_certificate(case("heptagon", "square", 1), cert([{"x": "1/2", "y": "1/2"}], "1")).valid)

    def test_a_radius_whose_square_is_in_the_field(self):
        for side, x, ok in (("sqrt(5)/2", "1/2", True), ("3*sqrt(5)/6", "1/2", True), ("sqrt(5/4)", "1/2", True), ("sqrt(4999)/sqrt(4000)", "1/2", False),
                            ("sqrt(5)/2", "1/2+" + TINY, False), ("sqrt(5)/2-0.1", "1/2", False), ("-sqrt(5)/2", "1/2", False),
                            ("sqrt(5)/(-2)", "1/2", False), ("sqrt(-5)/2", "1/2", False), ("0*sqrt(5)", "1/2", False), ("sqrt(5)*1000000", "1/2", False)):
            self.assertIs(check_certificate(case("square", "circle", 1), cert([{"x": x, "y": "0"}], side)).valid, ok, side)
        self.assertFalse(check_certificate(case("circle", "circle", 1), cert([{"x": "0", "y": "0"}], "sqrt(5)")).valid)  # a disc needs the radius itself
        self.assertFalse(check_certificate(case("square", "square", 1), cert([{"x": "1", "y": "1"}], "sqrt(5)")).valid)

    def test_field_and_side(self):
        one = [{"x": "1/2", "y": "1/2"}]
        for field in ([], {}, None, 3, "Q(sqrt7)"):
            self.assertFalse(check_certificate(case("square", "square", 1), dict(cert(one, "1"), field=field)).valid, field)
        for side, valid in (("1000000", True), ("1000000.1", False), ("1" + "0" * 400, False)):
            self.assertEqual(check_certificate(case("square", "square", 1), cert(one, side)).valid, valid, side[:20])

    def test_numbers_that_browsers_would_show_wrong(self):
        # 2.5, as a difference of two numbers of 30 digits: right, but a browser finds 0.
        side = "100000000000000000000000000000*sqrt(2)-141421356237309504880168872418.46980785696718753769"
        p = [{"x": "1", "y": "1/2"}]
        r = check_certificate(case("domino", "square", 1), cert(p, side, "Q(sqrt2)"))
        self.assertIn("side: too large, or lost to rounding", r.errors[0])
        big = "1" + "0" * 400
        r = check_certificate(case("domino", "square", 1), cert([dict(p[0], turn=big)], "5/2"))
        self.assertIn("piece 1 turn: too large", r.errors[0])
        # Rational numbers are computed exactly, however long.
        for good in (dict(p[0], x="1+(%s-%s)" % (big, big)), dict(p[0], y="%s1/(2*%s1)" % (big, big)), dict(p[0], y="1/2+0." + "0" * 400 + "1")):
            self.assertEqual(check_certificate(case("domino", "square", 1), cert([good], "5/2")).errors, [])

    def test_the_error_of_a_browser_is_measured_in_units(self):
        # 0 exactly, and 5e-11 in a browser: nothing next to a unit of 1, everything next to a tiny one.
        lost = "117994*(sqrt(2)*sqrt(2)-2)"
        p = [{"x": "1/2", "y": "1/2"}]
        self.assertTrue(check_certificate(case("square", "square", 1), cert(p, "1+" + lost, "Q(sqrt2)")).valid)
        small = [{"x": "0.000001/2", "y": "0.000001/2"}]
        r = check_certificate(case("square", "square", 1), cert(small, "0.000001+" + lost, "Q(sqrt2)", "0.000001"))
        self.assertIn("side: too large, or lost to rounding", r.errors[0])
        r = check_certificate(case("square", "square", 1), cert([dict(small[0], x="0.000001/2+" + lost)], "0.000001", "Q(sqrt2)", "0.000001"))
        self.assertIn("piece 1 x: too large, or lost to rounding", r.errors[0])
        r = check_certificate(case("square", "square", 1), cert(small, "0.000001", "Q(sqrt2)", "0.000001+" + lost))
        self.assertIn("unit: too large, or lost to rounding", r.errors[0])
        self.assertTrue(check_certificate(case("square", "square", 1), cert(small, "0.000001", "Q", "0.000001")).valid)

    def test_a_tiny_unit_is_refused(self):
        for unit in ("0.0000009", "0." + "0" * 30 + "1", "0." + "0" * 190 + "1", "0", "-1"):
            r = check_certificate(case("square", "square", 1), cert([{"x": "0", "y": "0"}], "1", "Q", unit))
            self.assertEqual(r.errors, ["unit must be at least 0.000001"], unit)

    def test_a_negative_radius_close_to_zero_is_refused(self):
        # Its square is large next to the unit, and its sign shows after 30 digits only.
        for unit in ("0." + "0" * 29 + "1", "0.000001", "1"):
            for side in ("sqrt(2)-sqrt(2)-0." + "0" * 28 + "13", "0-sqrt(2)*13", "sqrt(2)-1.5", "1/(sqrt(2)-1.41421356237309504881)"):
                r = check_certificate(case("square", "circle", 1), cert([{"x": "0", "y": "0"}], side, "Q(sqrt2)", unit))
                self.assertFalse(r.valid, (unit, side))
        self.assertTrue(check_certificate(case("square", "circle", 1), cert([{"x": "0", "y": "0"}], "sqrt(2)/2", "Q(sqrt2)")).valid)

    def test_spaces_that_only_python_knows(self):
        p = [{"x": "1/2", "y": "1/2"}]
        for c in "\x1c\x1d\x1e\x1f\x85\xa0\x00":
            self.assertFalse(check_certificate(case("square", "square", 1), cert(p, "1" + c)).valid, repr(c))
        self.assertTrue(check_certificate(case("square", "square", 1), cert(p, " 1 \t\r\n")).valid)

    def test_long_side(self):
        p = [{"x": "1/2", "y": "1/2"}]
        self.assertTrue(check_certificate(case("square", "square", 1), cert(p, "1." + "0" * 198)).valid)
        self.assertIn("side must have at most 200 characters", check_certificate(case("square", "square", 1), cert(p, "1." + "0" * 199)).errors)

    def test_exactness_of_rotation(self):
        from packing_verify.numbers import FIELDS
        from packing_verify.verify import rotation
        q = FIELDS["Q"]
        c, s = rotation(1, q(Fraction(1, 3)))
        self.assertEqual((c * c + s * s), q(1))
        self.assertEqual((c, s), (q(Fraction(-3, 5)), q(Fraction(4, 5))))


if __name__ == "__main__":
    unittest.main()
