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
files ("0.25", "3/7", "2 + 5*sqrt(2)/4") and a rigorous interval evaluator for
expressions that do not belong to any field of this module (published values
such as sqrt(5 + sqrt(5))).
"""

from __future__ import annotations

import re
from fractions import Fraction
from math import isfinite, isqrt, sqrt as float_sqrt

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
        if self.minpoly[-1] != 1 or self.degree < 1:
            raise ValueError("minimal polynomial must be monic of degree >= 1")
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
        if bits not in self._powers:
            lo, hi = self.alpha_interval(bits)
            pl, ph = [Fraction(1)], [Fraction(1)]
            for _ in range(1, self.degree):
                pl.append(pl[-1] * lo)
                ph.append(ph[-1] * hi)
            self._powers[bits] = (pl, ph)
        return self._powers[bits]

    # -- square roots
    def add_sqrt(self, square, root):
        square, root = self(square), self(root)
        if root * root != square or root.sign() <= 0:
            raise ValueError("bad square-root table entry in %s" % self.name)
        self._sqrt_table.append((square, root))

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
        raise NotInFieldError("sqrt(%s) is not in the field %s" % (x, self.name))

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
    """An element of a Field: sum of c[k] * alpha**k, k < degree."""

    __slots__ = ("field", "c", "_bounds")

    def __init__(self, field, coeffs):
        c = [Fraction(x) for x in coeffs]
        if len(c) > field.degree:
            c = _reduce(c, field)
        c += [Fraction(0)] * (field.degree - len(c))
        self.field = field
        self.c = tuple(c)
        self._bounds = None

    # -- arithmetic
    def _coerce(self, other):
        if isinstance(other, Num):
            if other.field is not self.field:
                raise NotInFieldError("numbers from fields %s and %s mixed" % (self.field.name, other.field.name))
            return other
        if isinstance(other, (int, Fraction)):
            return Num(self.field, [other])
        return NotImplemented

    def __add__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        return Num(self.field, [a + b for a, b in zip(self.c, other.c)])

    __radd__ = __add__

    def __neg__(self):
        return Num(self.field, [-a for a in self.c])

    def __sub__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        return Num(self.field, [a - b for a, b in zip(self.c, other.c)])

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        return Num(self.field, _reduce(_poly_mul(_trim(self.c), _trim(other.c)), self.field))

    __rmul__ = __mul__

    def inverse(self):
        p = _trim(self.c)
        if not p:
            raise ZeroDivisionError("division by zero")
        m = list(self.field.minpoly)
        # Extended Euclid: u*p + v*m = gcd = nonzero constant (m irreducible).
        r0, r1 = m, p
        s0, s1 = [], [Fraction(1)]
        while len(r1) > 1:
            q, r = _poly_divmod(r0, r1)
            r0, r1 = r1, r
            s0, s1 = s1, _poly_sub(s0, _poly_mul(q, s1))
        return Num(self.field, [x / r1[0] for x in s1])

    def __truediv__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return other
        return self * other.inverse()

    def __rtruediv__(self, other):
        return self.inverse() * other

    # -- exact tests
    def is_zero(self):
        return not any(self.c)

    def rational(self):
        """The value as a Fraction when it is rational, else None."""
        if any(self.c[1:]):
            return None
        return self.c[0]

    def enclose(self, bits=64):
        """Rationals (lo, hi) with lo <= self <= hi."""
        q = self.rational()
        if q is not None:
            return q, q
        pl, ph = self.field._power_bounds(bits)
        a = b = Fraction(0)
        for k, c in enumerate(self.c):
            if c > 0:
                a, b = a + c * pl[k], b + c * ph[k]
            elif c < 0:
                a, b = a + c * ph[k], b + c * pl[k]
        return a, b

    def bounds(self):
        """Integers (lo, hi) with lo <= self * 2**64 <= hi, computed once."""
        if self._bounds is None:
            lo, hi = self.enclose(64)
            self._bounds = (lo.numerator << 64) // lo.denominator, -((-hi.numerator << 64) // hi.denominator)
        return self._bounds

    def sign(self):
        """-1, 0 or 1, decided exactly."""
        if self.is_zero():
            return 0
        bits = 64
        while bits <= MAX_BITS:
            lo, hi = self.enclose(bits)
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
        return self.c == other.c

    def __hash__(self):
        return hash((self.field.name, self.c))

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
        bits = 64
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
    """p modulo the minimal polynomial of the field (which is monic)."""
    p = list(p)
    m, d = field.minpoly, field.degree
    for i in range(len(p) - 1, d - 1, -1):
        c = p[i]
        if c:
            for j in range(d):
                p[i - d + j] -= c * m[j]
            p[i] = Fraction(0)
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


FIELDS = _make_fields()


# ----------------------------------------------------------------------------
# Expressions:  expr := term (('+'|'-') term)* ; term := factor (('*'|'/') factor)* ;
# factor := ('+'|'-') factor | number | 'sqrt' '(' expr ')' | '(' expr ')' ;
# number := digits ['.' digits] | '.' digits

_TOKEN = re.compile(r"\s*(?:(\d+(?:\.\d+)?|\.\d+)|(sqrt)|([-+*/()]))", re.ASCII)


def _tokenize(text):
    if not isinstance(text, str):
        raise ParseError("numbers are written as strings, got %r" % (text,))
    if len(text) > 2000:
        raise ParseError("number string too long")
    if not text.isascii():  # the digits of other scripts would pass for digits
        raise ParseError("only ASCII characters are allowed in a number, got %s" % ascii(text)[:60])
    tokens, pos = [], 0
    text = text.rstrip()
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise ParseError("unexpected character in %r at position %d" % (text, pos))
        num, fn, op = m.groups()
        tokens.append(("num", num) if num else ("fn", fn) if fn else ("op", op))
        pos = m.end()
    if not tokens:
        raise ParseError("empty number")
    return tokens


def parse(text):
    """Syntax tree of a number string: ('num', Fraction) | ('neg', t) |
    ('+'|'-'|'*'|'/', a, b) | ('sqrt', t)."""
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


def _walk(tree, num, neg, sqrt, operate):
    """The value of a syntax tree. A sum or a product of many terms leans to the
    left: its terms are taken in a loop, so that only nesting recurses."""

    def ev(t):
        chain = []
        while t[0] in ("+", "-", "*", "/"):
            chain.append(t)
            t = t[1]
        v = num(t[1]) if t[0] == "num" else neg(ev(t[1])) if t[0] == "neg" else sqrt(ev(t[1]))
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

    return _walk(parse(text) if isinstance(text, str) else text, field, lambda a: -a, field.sqrt, operate)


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


def keeps_its_value(text, exact):
    """Is a number string still worth its exact value (a float) as a browser computes
    it to show and draw it: exactly while it is rational, in double precision after an
    irrational root? There, a difference of two huge numbers may show anything."""

    def operate(kind, a, b):
        if not (isinstance(a, Fraction) and isinstance(b, Fraction)):
            a, b = float(a), float(b)
        return a + b if kind == "+" else a - b if kind == "-" else a * b if kind == "*" else a / b

    def sqrt(a):
        root = _rational_sqrt(a) if isinstance(a, Fraction) else None
        return float_sqrt(a) if root is None else root

    try:
        v = float(_walk(parse(text), Fraction, lambda a: -a, sqrt, operate))
    except (OverflowError, ValueError, ZeroDivisionError):
        return False
    return isfinite(v) and abs(v - exact) <= 1e-9 * max(1, abs(exact))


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
    """Rationals (lo, hi) with lo <= value <= hi, for any number string."""

    def sqrt(a):
        lo, hi = a
        if hi < 0:
            raise ValueError("square root of a negative number in %r" % text)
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
            raise ZeroDivisionError("division by a number that may be zero in %r" % text)
        p = (al / bl, al / bh, ah / bl, ah / bh)
        return min(p), max(p)

    return _walk(parse(text) if isinstance(text, str) else text, lambda q: (q, q), lambda a: (-a[1], -a[0]), sqrt, operate)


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
        al, ah = enclose_expression(a, bits)
        bl, bh = enclose_expression(b, bits)
        if ah < bl:
            return -1
        if al > bh:
            return 1
        bits *= 4
    return None
