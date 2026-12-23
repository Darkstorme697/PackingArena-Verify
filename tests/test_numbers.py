import unittest
from fractions import Fraction
from math import isqrt

from packing_verify.numbers import (
    FIELDS,
    NotInFieldError,
    ParseError,
    compare,
    enclose_expression,
    evaluate,
    parse,
    parse_published,
)


class FieldArithmetic(unittest.TestCase):
    def test_rationals_are_exact(self):
        q = FIELDS["Q"]
        self.assertEqual(evaluate("0.1 + 0.2", q), evaluate("3/10", q))
        self.assertEqual(evaluate("1/0.128452388", q).rational(), Fraction(1000000000, 128452388))

    def test_sqrt3(self):
        f = FIELDS["Q(sqrt3)"]
        r3 = evaluate("sqrt(3)", f)
        self.assertEqual(r3 * r3, f(3))
        self.assertEqual(evaluate("2/sqrt(3)", f), evaluate("2*sqrt(3)/3", f))
        self.assertEqual(evaluate("sqrt(12)", f), 2 * r3)
        self.assertEqual(evaluate("sqrt(3/4)", f), r3 / 2)

    def test_sqrt2_sqrt3(self):
        f = FIELDS["Q(sqrt2,sqrt3)"]
        self.assertEqual(evaluate("sqrt(2)*sqrt(3)", f), evaluate("sqrt(6)", f))
        self.assertEqual(evaluate("(sqrt(2)+sqrt(3))*(sqrt(3)-sqrt(2))", f), f(1))

    def test_pentagon_field(self):
        f = FIELDS["Q(sin72)"]
        r5 = evaluate("sqrt(5)", f)
        self.assertEqual(r5 * r5, f(5))
        a = evaluate("sqrt(10+2*sqrt(5))", f)
        b = evaluate("sqrt(10-2*sqrt(5))", f)
        self.assertEqual(a * b, 4 * r5)  # sqrt(100 - 20)

    def test_inverse(self):
        for name, text in (("Q(sqrt2)", "1+sqrt(2)"), ("Q(sqrt2,sqrt3)", "1+sqrt(2)+sqrt(3)"), ("Q(sin72)", "3-sqrt(5)")):
            f = FIELDS[name]
            x = evaluate(text, f)
            self.assertEqual(x * x.inverse(), f(1))

    def test_nested_roots_found_in_their_field(self):
        for name, text, same in (
                ("Q(sqrt2)", "sqrt(3-2*sqrt(2))", "sqrt(2)-1"), ("Q(sqrt2)", "sqrt((3+2*sqrt(2))/9)", "(1+sqrt(2))/3"),
                ("Q(sqrt3)", "sqrt(7-4*sqrt(3))", "2-sqrt(3)"), ("Q(sqrt2,sqrt3)", "sqrt(5+2*sqrt(6))", "sqrt(2)+sqrt(3)"),
                ("Q(sqrt2,sqrt3)", "sqrt(5-2*sqrt(6))", "sqrt(3)-sqrt(2)"), ("Q(sin72)", "sqrt((3-sqrt(5))/2)", "(sqrt(5)-1)/2"),
                # As published for 2 and 3 pentagons.
                ("Q(sin72)", "sqrt(250+110*sqrt(5))", "sqrt(10+2*sqrt(5))*sqrt(5)*(3+sqrt(5))/2"),
                ("Q(sin72)", "sqrt(5+2*sqrt(5))", "sqrt(10-2*sqrt(5))*(3+sqrt(5))/4")):
            self.assertEqual(evaluate(text, FIELDS[name]), evaluate(same, FIELDS[name]), text)
        for name, text in (("Q(sqrt2)", "sqrt(1+sqrt(2))"), ("Q(sqrt2)", "sqrt(5+sqrt(2))"), ("Q(sin72)", "sqrt(1+sqrt(5))")):
            with self.assertRaises(NotInFieldError):
                evaluate(text, FIELDS[name])

    def test_heptagon_constants(self):
        for name in ("Q(sin(pi/7))", "Q(sqrt2,sin(pi/7))", "Q(sqrt3,sin(pi/7))", "Q(sin72,sin(pi/7))"):
            f = FIELDS[name]
            self.assertEqual(evaluate("(2*cos(pi/7))*(2*cos(pi/7))+4*sin(pi/7)*sin(pi/7)", f), f(4))
        for name in ("Q", "Q(sqrt3)", "Q(sin72)"):
            with self.assertRaises(NotInFieldError):
                evaluate("sin(pi/7)", FIELDS[name])
        lo, hi = enclose_expression("sin(pi/7)")
        self.assertTrue(lo <= Fraction("0.43388373911755812047576833285") < hi + Fraction(1, 10 ** 28) and hi - lo < Fraction(1, 10 ** 15))

    def test_sqrt_outside_field_is_refused(self):
        with self.assertRaises(NotInFieldError):
            evaluate("sqrt(2)", FIELDS["Q(sqrt3)"])
        with self.assertRaises(NotInFieldError):
            evaluate("sqrt(2)", FIELDS["Q"])
        with self.assertRaises(NotInFieldError):
            evaluate("sqrt(-3)", FIELDS["Q(sqrt3)"])


class Signs(unittest.TestCase):
    def test_tiny_differences_are_decided(self):
        f = FIELDS["Q(sqrt2)"]
        r2 = evaluate("sqrt(2)", f)
        close = f(Fraction(141421356237309504880168872420969807856967187537694, 10 ** 50))
        self.assertEqual((r2 - close).sign(), 1)
        self.assertEqual((close - r2).sign(), -1)
        self.assertEqual((r2 - r2).sign(), 0)

    def test_float_of_a_difference_of_huge_numbers(self):
        for digits in (30, 330):
            whole = isqrt(2 * 10 ** (2 * digits))
            more = isqrt(2 * 10 ** (2 * digits + 40))  # 20 digits further
            x = evaluate("1%s*sqrt(2)-%d" % ("0" * digits, whole), FIELDS["Q(sqrt2)"])
            self.assertAlmostEqual(float(x), float(Fraction(more, 10 ** 20) - whole), places=12)

    def test_comparisons(self):
        f = FIELDS["Q(sqrt3)"]
        self.assertTrue(evaluate("sqrt(3)", f) > evaluate("1.7320508", f))
        self.assertTrue(evaluate("sqrt(3)", f) < evaluate("1.7320509", f))

    def test_pentagon_signs(self):
        f = FIELDS["Q(sin72)"]
        golden = evaluate("(1+sqrt(5))/2", f)
        self.assertEqual((golden * golden - golden - 1).sign(), 0)
        self.assertEqual((golden - Fraction(1618033988749894, 10 ** 15)).sign(), 1)
        self.assertEqual((golden - Fraction(1618033988749895, 10 ** 15)).sign(), -1)


class Parsing(unittest.TestCase):
    def test_grammar(self):
        self.assertEqual(parse("-1"), ("neg", ("num", Fraction(1))))
        self.assertEqual(evaluate("2*(3-1)/4", FIELDS["Q"]), FIELDS["Q"](1))

    def test_rejects(self):
        for bad in ("", "1e-3", "1,5", "sqrt 2", "2**3", "abc", "1/", "(1", "0x10", "1 2", "pi", "sin", "sin(1)", "sin(pi/5)", "sin (pi/7)", "tan(pi/7)", "2sin(pi/7)", "sin(pi/7"):
            with self.assertRaises(ParseError, msg=bad):
                parse(bad)
        with self.assertRaises(ParseError):
            parse(0.5)  # numbers must be strings

    def test_only_ascii(self):
        for bad in ("\u0662", "1\u0662", "1.\u0665", "\uff11", "1\u00a0", "\u20031", "\ufeff1", "\u22121"):
            with self.assertRaises(ParseError, msg=ascii(bad)):
                parse(bad)
        for bad in ("\u0662", "2.\u0665+", "2\n"):
            with self.assertRaises(ParseError, msg=ascii(bad)):
                parse_published(bad)

    def test_long_and_nested(self):
        n = 900
        for text, value in (("+".join("1" * n), n), ("1" + "-1" * n, 1 - n), ("*".join("1" * n), 1), ("1" + "/1" * n, 1), ("8-4-2", 2), ("8/4/2", 1),
                            ("(" * 50 + "1" + ")" * 50, 1), ("-" * 50 + "1", 1), ("(" * 50 + "+".join("1" * n) + ")" * 50, n)):
            self.assertEqual(evaluate(text, FIELDS["Q"]), FIELDS["Q"](value), text[:60])
            self.assertEqual(enclose_expression(text), (value, value), text[:60])
        for bad in ("(" * 51 + "1" + ")" * 51, "-" * 51 + "1", "-" * 1999 + "1", "sqrt(" * 51 + "1" + ")" * 51):
            with self.assertRaises(ParseError, msg=bad[:60]):
                parse(bad)

    def test_enclosure(self):
        lo, hi = enclose_expression("(3*sqrt(2)+sqrt(10)+2*sqrt(5+sqrt(5)))/8", 80)
        self.assertTrue(lo <= hi and hi - lo < Fraction(1, 10 ** 20))
        self.assertTrue(Fraction("1.59811") < lo < Fraction("1.59812"))

    def test_enclosure_of_a_quotient_by_almost_nothing(self):
        tiny = "1/1" + 25 * "0"
        lo, hi = enclose_expression("6*(%s)/(sqrt(1/9)-1/3+%s)" % (tiny, tiny))
        self.assertTrue(lo <= 6 <= hi and hi - lo < Fraction(1, 10 ** 9))
        for zero in ("1/0", "1/(sqrt(2)-sqrt(2))"):
            self.assertRaises(ZeroDivisionError, enclose_expression, zero)
            self.assertIsNone(compare(zero, "1"))

    def test_a_long_number_can_be_refused(self):
        with self.assertRaises(NotInFieldError):
            evaluate("sqrt(1/(%s*sqrt(2)+sin(pi/7)))" % ("7" * 1000), FIELDS["Q(sin72,sin(pi/7))"])

    def test_published(self):
        self.assertEqual(parse_published("7.78498+"), (Fraction("7.78498"), Fraction("7.78499")))
        self.assertEqual(parse_published("2"), (Fraction(2), Fraction(3)))
        with self.assertRaises(ParseError):
            parse_published("7,78")


if __name__ == "__main__":
    unittest.main()
