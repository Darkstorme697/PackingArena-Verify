import unittest
from fractions import Fraction

from packing_verify.numbers import (
    FIELDS,
    NotInFieldError,
    ParseError,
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
        for bad in ("", "1e-3", "1,5", "sqrt 2", "2**3", "abc", "1/", "(1", "0x10", "1 2"):
            with self.assertRaises(ParseError, msg=bad):
                parse(bad)
        with self.assertRaises(ParseError):
            parse(0.5)  # numbers must be strings

    def test_enclosure(self):
        lo, hi = enclose_expression("(3*sqrt(2)+sqrt(10)+2*sqrt(5+sqrt(5)))/8", 80)
        self.assertTrue(lo <= hi and hi - lo < Fraction(1, 10 ** 20))
        self.assertTrue(Fraction("1.59811") < lo < Fraction("1.59812"))

    def test_published(self):
        self.assertEqual(parse_published("7.78498+"), (Fraction("7.78498"), Fraction("7.78499")))
        self.assertEqual(parse_published("2"), (Fraction(2), Fraction(3)))
        with self.assertRaises(ParseError):
            parse_published("7,78")


if __name__ == "__main__":
    unittest.main()
