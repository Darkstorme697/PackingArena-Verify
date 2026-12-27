"""Exact real numbers.

Every number of a certificate is an element of a real number field Q(alpha): a
polynomial in alpha with rational coefficients, where alpha is one fixed real
algebraic number, given by its minimal polynomial and a rational interval that
contains it and no other root.

* Equality is exact. An element is zero if and only if all its coefficients are
  zero: the minimal polynomial is irreducible, so no nonzero polynomial of
  smaller degree vanishes at alpha.
* The sign of a nonzero element is found by evaluating it on a rational interval
  around alpha with exact rational arithmetic. The interval is halved until the
  result no longer contains 0. Since the element is not zero, this ends.

No floating-point number is used to decide anything in this module.

The module also has a small expression language for numbers written in JSON
files ("0.25", "3/7", "2 + 5*sqrt(2)/4", "1/(2*sin(pi/7))") and a rigorous interval evaluator for
expressions that do not belong to any field of this module (published values
such as sqrt(5 + sqrt(5))).
"""

from __future__ import annotations

import re
from fractions import Fraction
from functools import lru_cache
from math import gcd, isfinite, isqrt, lcm, sqrt as float_sqrt

__all__ = [
    "FIELDS",
    "Field",
    "Num",
    "NotInFieldError",
    "ParseError",
    "UndecidedError",
    "parse",
    "evaluate",
    "enclose_expression",
    "keeps_its_value",
    "parse_published",
]

# Largest precision (bits of alpha) tried before giving up on a sign. Never
# reached in practice: 64 bits decide almost everything, and a nonzero element
# always gets decided eventually. Giving up makes the certificate invalid.
MAX_BITS = 1 << 14


class NotInFieldError(ValueError):
    """A number of the certificate cannot be written in the declared field."""


class ParseError(ValueError):
    """A number string does not follow the grammar of FORMAT.md."""


class UndecidedError(ArithmeticError):
    """A sign could not be decided within MAX_BITS (never expected)."""


# ----------------------------------------------------------------------------
# Polynomials with rational coefficients, lowest degree first.


def _trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def _poly_sub(a, b):
    n = max(len(a), len(b))
    return _trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def _poly_mul(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return _trim(out)


def _poly_divmod(a, b):
    a, b = _trim(a), _trim(b)
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 1)
    r = list(a)
    while len(r) >= len(b) and r:
        k = len(r) - len(b)
        c = r[-1] / b[-1]
        q[k] = c
        for i, y in enumerate(b):
            r[i + k] -= c * y
        r = _trim(r)
    return _trim(q), r


def _poly_value(p, x):
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


# ----------------------------------------------------------------------------
# Number fields


class Field:
    """Q(alpha) for a real algebraic number alpha > 0.

    minpoly: coefficients of the minimal polynomial of alpha, lowest degree
    first, monic, irreducible over Q. (lo, hi): rationals with 0 < lo < hi such
    that alpha is the only root of minpoly in [lo, hi]; checked at creation.
    """

    def __init__(self, name, minpoly, lo, hi, description):
        self.name = name
        self.description = description
        self.minpoly = [Fraction(c) for c in minpoly]
        self.degree = len(self.minpoly) - 1
        # Precision of a first look. In a high degree the terms are huge and cancel each other.
        self.bits = max(64, 16 * self.degree)
        if self.minpoly[-1] != 1 or self.degree < 1:
            raise ValueError("minimal polynomial must be monic of degree >= 1")
        self.reduction = [(j, int(c)) for j, c in enumerate(minpoly[:-1]) if c]
        lo, hi = Fraction(lo), Fraction(hi)
        if not 0 < lo < hi:
            raise ValueError("isolating interval must satisfy 0 < lo < hi")
        # One root in [lo, hi]: the polynomial changes sign and its derivative,
        # bounded by interval arithmetic, keeps one sign on [lo, hi].
        m = self.minpoly
        if _poly_value(m, lo) * _poly_value(m, hi) >= 0:
            raise ValueError("isolating interval of %s has no sign change" % name)
        deriv = [i * c for i, c in enumerate(m)][1:]
        d_lo, d_hi = _interval_poly(deriv, lo, hi)
        if d_lo <= 0 <= d_hi:
            raise ValueError("isolating interval of %s is not certified" % name)
        self._intervals = {0: (lo, hi)}
        self._powers = {}
        self._sqrt_table = [(self(1), self(1))]  # (square, root): elements with root > 0, root*root == square
        self.constants = {}  # "sin(pi/7)" and "cos(pi/7)", in the fields that hold them

    # -- elements
    def __call__(self, value):
        """The element for an int, a Fraction or a coefficient list."""
        if isinstance(value, Num):
            if value.field is not self:
                raise NotInFieldError("number from field %s used in %s" % (value.field.name, self.name))
            return value
        if isinstance(value, (list, tuple)):
            return Num(self, value)
        return Num(self, [Fraction(value)])

    @property
    def alpha(self):
        return Num(self, [0, 1])

    def __repr__(self):
        return "Field(%s)" % self.name

    # -- enclosures of alpha
    def alpha_interval(self, bits):
        """(lo, hi) rationals with lo < alpha < hi and hi - lo <= 2**-bits (when bits > 0)."""
        if bits not in self._intervals:
            lo, hi = self._intervals[max(b for b in self._intervals if b < bits)]
            m = self.minpoly
            s_lo = _poly_value(m, lo) > 0
            width = Fraction(1, 1 << bits)
            while hi - lo > width:
                mid = (lo + hi) / 2
                v = _poly_value(m, mid)
                if v == 0:  # impossible for an irrational alpha; kept for safety
                    lo = hi = mid
                    break
                if (v > 0) == s_lo:
                    lo = mid
                else:
                    hi = mid
            self._intervals[bits] = (lo, hi)
        return self._intervals[bits]

    def _power_bounds(self, bits):
        """Integers (lows, highs, scale) with lows[k] <= alpha**k * scale <= highs[k]."""
        if bits not in self._powers:
            lo, hi = self.alpha_interval(bits)
            scale = 1 << (bits + 8)
            pl, ph, a, b = [], [], Fraction(scale), Fraction(scale)
            for _ in range(self.degree):
                pl.append(a.numerator // a.denominator)
                ph.append(-(-b.numerator // b.denominator))
                a, b = a * lo, b * hi
            self._powers[bits] = (pl, ph, scale)
        return self._powers[bits]

    # -- square roots
    def add_sqrt(self, square, root):
        square, root = self(square), self(root)
        if root * root != square or root.sign() <= 0:
            raise ValueError("bad square-root table entry in %s" % self.name)
        self._sqrt_table.append((square, root))

    @lru_cache(maxsize=1000)  # the same few roots come back all along a certificate
    def sqrt(self, x):
        """The nonnegative square root of x, if it is found in this field: x is an
        entry of the table times the square of a rational or of some p + q*sqrt(d)."""
        x = self(x)
        s = x.sign()
        if s < 0:
            raise NotInFieldError("square root of a negative number")
        if s == 0:
            return self(0)
        for square, root in self._sqrt_table:
            r = self._sqrt_in_subfield(x / square)
            if r is not None:
                return root * r
        raise NotInFieldError("a square root is not in the field %s" % self.name)  # Python may refuse to print x

    def _sqrt_in_subfield(self, y):
        """The root of y > 0 when it is rational, or p + q*sqrt(d) with sqrt(d) in the table."""
        a = y.rational()
        if a is not None:
            r = _rational_sqrt(a)
            return None if r is None else self(r)
        for square, root in self._sqrt_table[1:]:
            d = square.rational()
            if d is None:
                continue
            # y = a + b*sqrt(d) is the square of p + q*sqrt(d): p*p + d*q*q = a, 2*p*q = b.
            k = next(k for k in range(1, self.degree) if root.c[k])
            b = y.c[k] / root.c[k]
            a = (y - root * b).rational()
            norm = None if a is None else _rational_sqrt(a * a - d * b * b)
            # p*p is (a + norm)/2, or (a - norm)/2: then y/d, tried as well by sqrt, has the first form.
            p = None if norm is None else _rational_sqrt((a + norm) / 2)
            if p:
                r = root * (b / (2 * p)) + p
                if r * r == y:
                    return r if r.sign() > 0 else -r
        return None


def _rational_sqrt(q):
    """sqrt(q) as a Fraction when q >= 0 is the square of a rational, else None."""
    q = Fraction(q)
    if q < 0:
        return None
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    if a * a == q.numerator and b * b == q.denominator:
        return Fraction(a, b)
    return None


def _interval_poly(p, lo, hi):
    """Bounds of p(x) for x in [lo, hi], 0 < lo, by termwise interval arithmetic."""
    a = b = Fraction(0)
    xl = xh = Fraction(1)
    for c in p:
        if c >= 0:
            a, b = a + c * xl, b + c * xh
        else:
            a, b = a + c * xh, b + c * xl
        xl, xh = xl * lo, xh * hi
    return a, b


class Num:
    """An element of a Field: the sum of p[k] * alpha**k, k < degree, over d. All integers, without a common divisor, and d > 0."""

    __slots__ = ("field", "p", "d", "_bounds")

    def __init__(self, field, coeffs):
        coeffs = [x if type(x) is Fraction else Fraction(x) for x in coeffs]
        d = lcm(*(x.denominator for x in coeffs))
        self._set(field, [x.numerator * (d // x.denominator) for x in coeffs], d)

    def _set(self, field, p, d):
        if len(p) > field.degree:
            p = _reduce(p, field)
        g = gcd(d, *p)
        if g > 1:
            p, d = [x // g for x in p], d // g
        self.field, self.d, self._bounds = field, d, None
        self.p = tuple(p) + (0,) * (field.degree - len(p))

    def _new(self, p, d):
        new = Num.__new__(Num)
        new._set(self.field, p, d)
        return new

    @property
    def c(self):
        """The rational coefficients."""
        return tuple(Fraction(x, self.d) for x in self.p)

    # -- arithmetic
    def _coerce(self, other):
        if isinstance(other, Num):
            if other.field is not self.field:
                raise NotInFieldError("numbers from fields %s and %s mixed" % (self.field.name, other.field.name))
            return other
        if isinstance(other, (int, Fraction)):
            return self._new([other.numerator], other.denominator)
        return NotImplemented

    def __add__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        d, e = self.d, other.d
        if d == e:
            return self._new([a + b for a, b in zip(self.p, other.p)], d)
        return self._new([a * e + b * d for a, b in zip(self.p, other.p)], d * e)

    __radd__ = __add__

    def __neg__(self):
        return self._new([-a for a in self.p], self.d)

    def __sub__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        d, e = self.d, other.d
        if d == e:
            return self._new([a - b for a, b in zip(self.p, other.p)], d)
        return self._new([a * e - b * d for a, b in zip(self.p, other.p)], d * e)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        out = [0] * (2 * self.field.degree - 1)
        terms = [(j, b) for j, b in enumerate(other.p) if b]
        for i, a in enumerate(self.p):
            if a:
                for j, b in terms:
                    out[i + j] += a * b
        return self._new(out, self.d * other.d)

    __rmul__ = __mul__

    def inverse(self):
        p = _trim(map(Fraction, self.p))
        if not p:
            raise ZeroDivisionError("division by zero")
        if len(p) == 1:
            return Num(self.field, [self.d / p[0]])
        m = list(self.field.minpoly)
        # Extended Euclid: u*p + v*m = gcd = nonzero constant (m irreducible).
        r0, r1 = m, p
        s0, s1 = [], [Fraction(1)]
        while len(r1) > 1:
            q, r = _poly_divmod(r0, r1)
            r0, r1 = r1, r
            s0, s1 = s1, _poly_sub(s0, _poly_mul(q, s1))
        return Num(self.field, [self.d * x / r1[0] for x in s1])

    def __truediv__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        return self * other.inverse()

    def __rtruediv__(self, other):
        return self.inverse() * other

    # -- exact tests
    def is_zero(self):
        return not any(self.p)

    def rational(self):
        """The value as a Fraction when it is rational, else None."""
        return None if any(self.p[1:]) else Fraction(self.p[0], self.d)

    def _enclose(self, bits):
        """Integers (lo, hi, scale), scale > 0, with lo <= self * scale <= hi."""
        if not any(self.p[1:]):
            return self.p[0], self.p[0], self.d
        pl, ph, scale = self.field._power_bounds(bits)
        a = b = 0
        for m, lo, hi in zip(self.p, pl, ph):
            if m > 0:
                a, b = a + m * lo, b + m * hi
            elif m < 0:
                a, b = a + m * hi, b + m * lo
        return a, b, self.d * scale

    def enclose(self, bits=64):
        """Rationals (lo, hi) with lo <= self <= hi."""
        lo, hi, scale = self._enclose(bits)
        return Fraction(lo, scale), Fraction(hi, scale)

    def bounds(self):
        """Integers (lo, hi) with lo <= self * 2**64 <= hi, computed once."""
        if self._bounds is None:
            lo, hi, scale = self._enclose(self.field.bits)
            self._bounds = (lo << 64) // scale, -((-hi << 64) // scale)
        return self._bounds

    def sign(self):
        """-1, 0 or 1, decided exactly."""
        if self.is_zero():
            return 0
        bits = self.field.bits
        while bits <= MAX_BITS:
            lo, hi, _scale = self._enclose(bits)
            if lo > 0:
                return 1
            if hi < 0:
                return -1
            bits *= 2
        raise UndecidedError("sign not decided within %d bits" % MAX_BITS)

    def __eq__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return False
        return self.d == other.d and self.p == other.p

    def __hash__(self):
        return hash((self.field.name, self.p, self.d))

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def __float__(self):
        """For display only, right to about 14 digits. Never used in a decision."""
        bits = self.field.bits
        lo, hi = self.enclose(bits)
        while (hi - lo) * (1 << 48) > max(abs(lo), abs(hi)) and bits < MAX_BITS:
            bits *= 4
            lo, hi = self.enclose(bits)
        return float((lo + hi) / 2)

    def __repr__(self):
        terms = []
        for k, c in enumerate(self.c):
            if c:
                terms.append(str(c) if k == 0 else "%s*a^%d" % (c, k))
        return "(%s in %s)" % (" + ".join(terms) or "0", self.field.name)


def _reduce(p, field):
    """p modulo the minimal polynomial of the field, which is monic with integer coefficients."""
    p = list(p)
    m, d = field.reduction, field.degree
    for i in range(len(p) - 1, d - 1, -1):
        c = p[i]
        if c:
            for j, a in m:
                p[i - d + j] -= c * a
    return p[:d]


def _make_fields():
    fields = {}

    q = Field("Q", [-1, 1], Fraction(1, 2), 2, "rational numbers")
    fields[q.name] = q

    r2 = Field("Q(sqrt2)", [-2, 0, 1], 1, 2, "alpha = sqrt(2)")
    r2.add_sqrt(2, r2.alpha)
    fields[r2.name] = r2

    r3 = Field("Q(sqrt3)", [-3, 0, 1], 1, 2, "alpha = sqrt(3)")
    r3.add_sqrt(3, r3.alpha)
    fields[r3.name] = r3

    # alpha = sqrt(2) + sqrt(3): alpha^3 = 11 sqrt(2) + 9 sqrt(3).
    r23 = Field("Q(sqrt2,sqrt3)", [1, 0, -10, 0, 1], 3, 4, "alpha = sqrt(2) + sqrt(3)")
    a = r23.alpha
    s2 = (a * a * a - 9 * a) / 2
    s3 = (11 * a - a * a * a) / 2
    r23.add_sqrt(2, s2)
    r23.add_sqrt(3, s3)
    r23.add_sqrt(6, s2 * s3)
    fields[r23.name] = r23

    # alpha = sqrt(10 + 2 sqrt(5)) = 4 sin(72 deg): the field of the regular pentagon.
    p5 = Field("Q(sin72)", [80, 0, -20, 0, 1], Fraction(7, 2), 4, "alpha = sqrt(10 + 2*sqrt(5)) = 4*sin(72 deg)")
    b = p5.alpha
    s5 = (b * b - 10) / 2
    p5.add_sqrt(5, s5)
    p5.add_sqrt(10 + 2 * s5, b)
    p5.add_sqrt(10 - 2 * s5, 4 * s5 / b)
    fields[p5.name] = p5

    # alpha = 2 cos(9 deg), and c(k) = 2 cos(9k deg): sqrt(2) with the regular pentagon.
    p52 = Field("Q(sqrt2,sin72)", [1, 0, -12, 0, 19, 0, -8, 0, 1], Fraction(79, 40), Fraction(99, 50), "alpha = 2*cos(9 deg)")
    c = _cosines(p52)
    _add_pentagon_roots(p52, 2, c(5), 2 * c(4) - 1, 2 * c(2))
    fields[p52.name] = p52

    # alpha = 2 cos(6 deg), and c(k) = 2 cos(6k deg): sqrt(3) with the regular pentagon.
    p53 = Field("Q(sqrt3,sin72)", [1, 0, -8, 0, 14, 0, -7, 0, 1], Fraction(397, 200), Fraction(199, 100), "alpha = 2*cos(6 deg)")
    c = _cosines(p53)
    _add_pentagon_roots(p53, 3, c(5), 2 * c(6) - 1, 2 * c(3))
    fields[p53.name] = p53

    # alpha = 2 cos(pi/m), and c(k) = 2 cos(k pi/m): the regular heptagon, whose sines and cosines
    # are not written with square roots, alone (m = 14), then with sqrt(2), sqrt(3) and the pentagon.
    h7 = Field("Q(sin(pi/7))", [-7, 0, 14, 0, -7, 0, 1], Fraction(97, 50), Fraction(39, 20), "alpha = 2*cos(pi/14)")
    c = _cosines(h7)
    _add_heptagon(h7, c(5), c(2))
    fields[h7.name] = h7

    h72 = Field("Q(sqrt2,sin(pi/7))", [1, 0, -24, 0, 86, 0, -104, 0, 53, 0, -12, 0, 1],
                Fraction(198742, 10 ** 5), Fraction(198743, 10 ** 5), "alpha = 2*cos(pi/28)")
    c = _cosines(h72)
    h72.add_sqrt(2, c(7))
    _add_heptagon(h72, c(10), c(4))
    fields[h72.name] = h72

    h73 = Field("Q(sqrt3,sin(pi/7))", [1, 0, -16, 0, 60, 0, -78, 0, 44, 0, -11, 0, 1],
                Fraction(199440, 10 ** 5), Fraction(199441, 10 ** 5), "alpha = 2*cos(pi/42)")
    c = _cosines(h73)
    h73.add_sqrt(3, c(7))
    _add_heptagon(h73, c(15), c(6))
    fields[h73.name] = h73

    h75 = Field("Q(sin72,sin(pi/7))",
                [1, 0, -48, 0, 628, 0, -3498, 0, 10032, 0, -16511, 0, 16757, 0, -10949, 0, 4692, 0, -1311, 0, 230, 0, -23, 0, 1],
                Fraction(199798613308262, 10 ** 14), Fraction(199798613308263, 10 ** 14), "alpha = 2*cos(pi/70)")
    c = _cosines(h75)
    r5, b = 2 * c(14) - 1, 2 * c(7)
    h75.add_sqrt(5, r5)
    h75.add_sqrt(10 + 2 * r5, b)
    h75.add_sqrt(10 - 2 * r5, 4 * r5 / b)
    _add_heptagon(h75, c(25), c(10))
    fields[h75.name] = h75
    return fields


def _cosines(field):
    """k -> 2 cos(k t), in a field where alpha = 2 cos(t)."""

    def c(k):
        a, b = field(2), field.alpha
        for _ in range(k):
            a, b = b, field.alpha * b - a  # 2 cos((k+1)t) = 2 cos(t) * 2 cos(kt) - 2 cos((k-1)t)
        return a

    return c


def _add_pentagon_roots(field, d, root, r5, b):
    """The roots of a field that holds sqrt(d), sqrt(5) and b = sqrt(10 + 2 sqrt(5)) = 4 sin(72 deg)."""
    small = 4 * r5 / b  # sqrt(10 - 2 sqrt(5))
    field.add_sqrt(d, root)
    field.add_sqrt(5, r5)
    field.add_sqrt(5 * d, r5 * root)
    for square, r in ((10 + 2 * r5, b), (10 - 2 * r5, small)):
        field.add_sqrt(square, r)
        field.add_sqrt(d * square, root * r)


def _add_heptagon(field, twice_sin, twice_cos):
    """The sine and the cosine of pi/7 in a field that holds them, and with them sqrt(7),
    which is 8 sin(pi/7) sin(2 pi/7) sin(3 pi/7)."""
    s, c = twice_sin / 2, twice_cos / 2
    field.constants = {"sin(pi/7)": s, "cos(pi/7)": c}
    root = 8 * s * (2 * s * c) * (3 * s - 4 * s * s * s)
    for square, r in field._sqrt_table[:]:
        field.add_sqrt(7 * square, root * r)


FIELDS = _make_fields()


# ----------------------------------------------------------------------------
# Expressions:  expr := term (('+'|'-') term)* ; term := factor (('*'|'/') factor)* ;
# factor := ('+'|'-') factor | number | 'sqrt' '(' expr ')' | '(' expr ')' | 'sin(pi/7)' | 'cos(pi/7)' ;
# number := digits ['.' digits] | '.' digits

_TOKEN = re.compile(r"\s*(?:(\d+(?:\.\d+)?|\.\d+)|(sqrt)|([-+*/()])|((?:sin|cos)\(pi/7\)))", re.ASCII)


def _tokenize(text):
    if not isinstance(text, str):
        raise ParseError("numbers are written as strings, got %r" % (text,))
    if len(text) > 2000:
        raise ParseError("number string too long")
    if not text.isascii():  # the digits of other scripts would pass for digits
        raise ParseError("only ASCII characters are allowed in a number, got %s" % ascii(text)[:60])
    tokens, pos = [], 0
    text = text.rstrip(" \t\n\r\f\v")  # not \x1c to \x1f, which only Python takes for spaces
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise ParseError("unexpected character in %r at position %d" % (text, pos))
        num, fn, op, constant = m.groups()
        tokens.append(("num", num) if num else ("fn", fn) if fn else ("op", op) if op else ("const", constant))
        pos = m.end()
    if not tokens:
        raise ParseError("empty number")
    return tokens


def parse(text):
    """Syntax tree of a number string: ('num', Fraction) | ('neg', t) |
    ('+'|'-'|'*'|'/', a, b) | ('sqrt', t) | ('const', 'sin(pi/7)' or 'cos(pi/7)')."""
    tokens = _tokenize(text)
    pos = 0

    def peek():
        return tokens[pos] if pos < len(tokens) else (None, None)

    def take(kind=None, value=None):
        nonlocal pos
        tok = peek()
        if tok[0] is None or (kind and tok[0] != kind) or (value and tok[1] != value):
            raise ParseError("malformed number %r" % text)
        pos += 1
        return tok

    def expr(depth):
        node = term(depth)
        while peek() in (("op", "+"), ("op", "-")):
            op = take()[1]
            node = (op, node, term(depth))
        return node

    def term(depth):
        node = factor(depth)
        while peek() in (("op", "*"), ("op", "/")):
            op = take()[1]
            node = (op, node, factor(depth))
        return node

    def factor(depth):
        if depth > 50:
            raise ParseError("number nested too deeply")
        tok = peek()
        if tok in (("op", "-"), ("op", "+")):
            take()
            inner = factor(depth + 1)
            return ("neg", inner) if tok[1] == "-" else inner
        if tok[0] == "num":
            take()
            return ("num", Fraction(tok[1]))
        if tok[0] == "const":
            take()
            return tok
        if tok[0] == "fn":
            take()
            take("op", "(")
            inner = expr(depth + 1)
            take("op", ")")
            return ("sqrt", inner)
        if tok == ("op", "("):
            take()
            inner = expr(depth + 1)
            take("op", ")")
            return inner
        raise ParseError("malformed number %r" % text)

    tree = expr(0)
    if pos != len(tokens):
        raise ParseError("malformed number %r" % text)
    return tree


def _walk(tree, num, neg, sqrt, operate, constant):
    """The value of a syntax tree. A sum or a product of many terms leans to the
    left: its terms are taken in a loop, so that only nesting recurses."""

    def ev(t):
        chain = []
        while t[0] in ("+", "-", "*", "/"):
            chain.append(t)
            t = t[1]
        v = num(t[1]) if t[0] == "num" else neg(ev(t[1])) if t[0] == "neg" else constant(t[1]) if t[0] == "const" else sqrt(ev(t[1]))
        for op, _left, right in reversed(chain):
            v = operate(op, v, ev(right))
        return v

    return ev(tree)


def evaluate(text, field):
    """Exact value of a number string in a field (NotInFieldError if impossible)."""

    def operate(kind, a, b):
        if kind == "+":
            return a + b
        if kind == "-":
            return a - b
        if kind == "*":
            return a * b
        if b.is_zero():
            raise ZeroDivisionError("division by zero in %r" % text)
        return a / b

    def constant(name):
        if name not in field.constants:
            raise NotInFieldError("%s is not in the field %s" % (name, field.name))
        return field.constants[name]

    return _walk(parse(text) if isinstance(text, str) else text, field, lambda a: -a, field.sqrt, operate, constant)


def evaluate_square(text, field):
    """Exact square of a number string. It may be in the field when the number is not: sqrt(65)/2."""

    def square(t):
        chain = []
        while t[0] in ("*", "/"):
            chain.append(t)
            t = t[1]
        v = evaluate(t[1] if t[0] == "sqrt" else t, field)
        if t[0] != "sqrt":
            v = v * v
        elif v.sign() < 0:
            raise NotInFieldError("square root of a negative number")
        for op, _left, right in reversed(chain):
            v = v * square(right) if op == "*" else v / square(right)
        return v

    return square(parse(text) if isinstance(text, str) else text)


def rational(text):
    """The value of a number string as a Fraction, or None when a root or a constant is not rational."""

    def operate(kind, a, b):
        if a is None or b is None:
            return None
        return a + b if kind == "+" else a - b if kind == "-" else a * b if kind == "*" else a / b

    return _walk(parse(text), Fraction, lambda a: None if a is None else -a, lambda a: None if a is None else _rational_sqrt(a), operate, lambda name: None)


def keeps_its_value(text, exact, scale=1.0):
    """Is a number string still worth its exact value (a float) as a browser computes
    it to show and draw it: exactly while it is rational, in double precision after an
    irrational root? There, a difference of two huge numbers may show anything.
    The error may be 1e-9 of the value, or of the scale (the length of a piece unit for
    coordinates) when the value is smaller: never an amount that ignores the unit."""

    def operate(kind, a, b):
        if not (isinstance(a, Fraction) and isinstance(b, Fraction)):
            a, b = float(a), float(b)
        return a + b if kind == "+" else a - b if kind == "-" else a * b if kind == "*" else a / b

    def sqrt(a):
        root = _rational_sqrt(a) if isinstance(a, Fraction) else None
        return float_sqrt(a) if root is None else root

    try:
        v = float(_walk(parse(text), Fraction, lambda a: -a, sqrt, operate, lambda name: float(FIELDS["Q(sin(pi/7))"].constants[name])))
    except (OverflowError, ValueError, ZeroDivisionError):
        return False
    return isfinite(v) and abs(v - exact) <= 1e-9 * max(scale, abs(exact))


# ----------------------------------------------------------------------------
# Rigorous enclosure of any expression (used for published values only)


def _sqrt_down(x, bits):
    x = max(Fraction(x), Fraction(0))
    scale = 1 << (2 * bits)
    return Fraction(isqrt((x.numerator * scale) // x.denominator), 1 << bits)


def _sqrt_up(x, bits):
    x = Fraction(x)
    scale = 1 << (2 * bits)
    n = -((-x.numerator * scale) // x.denominator)  # ceil(x * 4**bits)
    r = isqrt(n)
    if r * r < n:
        r += 1
    return Fraction(r, 1 << bits)


def enclose_expression(text, bits=64):
    """Rationals (lo, hi) with lo <= value <= hi, for any number string or syntax tree."""
    tree = parse(text) if isinstance(text, str) else text
    while True:
        try:
            return _enclose(tree, bits)
        except ZeroDivisionError:  # the divisor may only be close to zero
            if bits >= MAX_BITS:
                raise
            bits *= 4


def _enclose(tree, bits):
    def sqrt(a):
        lo, hi = a
        if hi < 0:
            raise ValueError("square root of a negative number")
        return _sqrt_down(lo, bits), _sqrt_up(hi, bits)

    def operate(kind, a, b):
        (al, ah), (bl, bh) = a, b
        if kind == "+":
            return al + bl, ah + bh
        if kind == "-":
            return al - bh, ah - bl
        if kind == "*":
            p = (al * bl, al * bh, ah * bl, ah * bh)
            return min(p), max(p)
        if bl <= 0 <= bh:
            raise ZeroDivisionError("division by a number that may be zero")
        p = (al / bl, al / bh, ah / bl, ah / bh)
        return min(p), max(p)

    return _walk(tree, lambda q: (q, q), lambda a: (-a[1], -a[0]), sqrt, operate,
                 lambda name: FIELDS["Q(sin(pi/7))"].constants[name].enclose(bits))


_PUBLISHED = re.compile(r"(\d+)(?:\.(\d+))?(\+?)", re.ASCII)


def parse_published(text):
    """A published decimal such as "7.78498+" -> (lower, upper): the value v
    satisfies lower <= v < upper (digits shown, the rest cut off)."""
    m = _PUBLISHED.fullmatch(text or "")
    if not m:
        raise ParseError("published value %r is not a decimal like 3.141+" % (text,))
    whole, frac, _plus = m.groups()
    frac = frac or ""
    lower = Fraction(whole + ("." + frac if frac else ""))
    return lower, lower + Fraction(1, 10 ** len(frac))


def compare(a, b, bits=64):
    """Sign of a - b for two number strings when it can be decided by enclosures,
    refining up to MAX_BITS; None if they still overlap (possibly equal)."""
    while bits <= MAX_BITS:
        try:
            al, ah = enclose_expression(a, bits)
            bl, bh = enclose_expression(b, bits)
        except ZeroDivisionError:
            return None
        if ah < bl:
            return -1
        if al > bh:
            return 1
        bits *= 4
    return None
