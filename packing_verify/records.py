"""Record files: one case (piece, container, n), its best known value, and the
coordinates when they are known. See FORMAT.md."""

from __future__ import annotations

import json
import math
import re
import unicodedata
from fractions import Fraction

from .numbers import (FIELDS, MAX_BITS, NotInFieldError, ParseError, enclose_expression, evaluate, evaluate_square, keeps_its_value, parse,
                      parse_published, rational)
from .shapes import CONTAINERS, FREE, PIECES
from .verify import MAX_PIECES, check_certificate

RECORD_FORMAT = "packing-arena-record-1"
SUBMISSION_FORMAT = "packing-arena-submission-1"
FAMILIES_FORMAT = "packing-arena-families-1"

MAX_FILE_BYTES = 2_000_000

CREDIT_SLOTS = ("first_lean_proof", "best_proof", "lower_bound")
SHA256 = re.compile(r"[0-9a-f]{64}")
DATE = re.compile(r"^\d{4}(-(0[1-9]|1[0-2])(-(0[1-9]|[12]\d|3[01]))?)?$")

# A certificate attached to an exact value that it does not reach exactly (its
# coordinates were rounded) must stay within this distance of it. This is not a
# tolerance of the packing check, which is exact: it only ties a rounded
# certificate to the value it illustrates. Two sides that differ by less stand for the same value.
ROUNDED_CERTIFICATE_GAP = Fraction(1, 10 ** 6)

# An https link to a host name with a dot: no address, no user:password@. The
# host is ASCII, and "xn--" (its form for other letters) is refused, so that no
# letter can pass for another one.
MAX_LINK = 500
LINK = re.compile(r"https://((?:(?!xn--)[a-z0-9-]+\.)+(?!xn--)[a-z][a-z0-9-]+)(?::([0-9]{1,5}))?(?:[/?#].*)?", re.IGNORECASE | re.ASCII)

# Joiners that some scripts and emoji need, and letters that show nothing.
JOINERS = "\u200c\u200d"
BLANKS = "\u115f\u1160\u2800\u3164\uffa0"

# Real bounds are far shorter. A long chain of roots that no field holds would
# be enclosed at full precision for minutes.
MAX_BOUND = 200


class Report:
    def __init__(self, name):
        self.name = name
        self.errors = []
        self.notes = []

    @property
    def ok(self):
        return not self.errors

    def error(self, where, message):
        self.errors.append("%s: %s" % (where, message) if where else message)

    def to_json(self):
        return {"file": self.name, "ok": self.ok, "errors": self.errors, "notes": self.notes}


# ----------------------------------------------------------------------------
# values


def is_truncated(value):
    return isinstance(value, str) and value.endswith("+")


def is_exact(value):
    """Is it an exact form ("27/8", "3+sqrt(2)/2")? A decimal ("3.304764870963", "1/0.126145484") is the
    side of coordinates, close to the best one. So is a decimal written as a fraction of large integers."""
    if not isinstance(value, str) or "." in value or is_truncated(value):
        return False
    try:
        fraction = rational(value)
    except (ValueError, ArithmeticError):  # not a number: check_record says it
        return True
    return fraction is None or fraction.denominator < 10 ** 6


def known_digits(entry):
    """The digits D+ published by the source, when they are all that is known of the
    value reached by the person who found the packing, or None."""
    if is_truncated(entry["value"]):
        return entry["value"]
    return None if is_exact(entry["value"]) else entry.get("published")


def value_interval(value, bits=64):
    """Rationals (lo, hi) with lo <= value <= hi (or < hi for a truncated value).
    A value is a string of a record file or a syntax tree of numbers.parse."""
    if is_truncated(value):
        return parse_published(value)
    return enclose_expression(value, bits)


def _prove(test, start=64):
    """Run test(bits) with growing precision until it returns True or False."""
    bits = start
    while bits <= MAX_BITS:
        r = test(bits)
        if r is not None:
            return r
        bits *= 4
    return None


def check_published(value, published):
    """Does the exact value agree with the published decimal (digits shown)?"""
    lower, upper = parse_published(published)

    def test(bits):
        lo, hi = enclose_expression(value, bits)
        if lower <= lo and hi < upper:
            return True
        if hi < lower or lo >= upper:
            return False
        return None

    return _prove(test)


def _in_one_field(a, b):
    """Two exact values as numbers of the first field that holds both, or two positive ones by their squares, or None."""
    for read in (evaluate, evaluate_square):
        for field in FIELDS.values():
            try:
                return read(a, field), read(b, field)
            except NotInFieldError:
                pass
        try:
            if enclose_expression(a)[0] <= 0 or enclose_expression(b)[0] <= 0:
                return None
        except ZeroDivisionError:  # a divisor not yet told from zero
            return None
    return None


def compare_values(a, b):
    """-1, 0 or 1 when a < b, a == b, a > b; None if unknown: b lies within the
    published digits of a (or a of b), or no field holds two values that seem equal."""
    if a == b and not is_truncated(a):
        return 0  # the same text, even with roots that no field holds
    def test(bits):
        try:
            al, ah = value_interval(a, bits)
            bl, bh = value_interval(b, bits)
        except ZeroDivisionError:  # a divisor not yet told from zero
            return None
        if ah < bl or (is_truncated(a) and ah <= bl):
            return -1
        if bh < al or (is_truncated(b) and bh <= al):
            return 1
        return None

    apart = test(64)  # much faster than a common field, which only equal values need
    if apart is None and not is_truncated(a) and not is_truncated(b):
        pair = _in_one_field(a, b)
        if pair:
            return (pair[0] - pair[1]).sign()
    return apart or _prove(test)


# Areas of the unit shapes. Two shapes can only fill each other when their areas have a rational ratio.
AREAS = {"square": (2, "tan"), "tan": (1, "tan"), "domino": (4, "tan"), "l-tromino": (6, "tan"), "t-tetromino": (8, "tan"), "x-pentomino": (10, "tan"), "triangle": (1, "triangle"),
         "hexagon": (6, "triangle"), "circle": (4, "quarter-circle"), "semicircle": (2, "quarter-circle"), "quarter-circle": (1, "quarter-circle"),
         "pentagon": (1, "pentagon"), "heptagon": (1, "heptagon"), "octagon": (1, "octagon")}


# The smallest circle around one piece, and the smallest container around one circle, which is then the largest circle inside it.
AROUND = {"triangle": "1/sqrt(3)", "square": "1/sqrt(2)", "pentagon": "sqrt((5+sqrt(5))/10)", "hexagon": "1", "heptagon": "1/(2*sin(pi/7))",
          "octagon": "sqrt(1+1/sqrt(2))", "tan": "1/sqrt(2)", "domino": "sqrt(5)/2", "l-tromino": "sqrt(2)", "t-tetromino": "sqrt(10)/2", "x-pentomino": "sqrt(10)/2",
          "semicircle": "1", "quarter-circle": "1/sqrt(2)"}
INSIDE = {"triangle": "2*sqrt(3)", "square": "2", "pentagon": "2*sqrt(5-2*sqrt(5))", "hexagon": "2/sqrt(3)", "heptagon": "2*sin(pi/7)/cos(pi/7)",
          "octagon": "2*sqrt(2)-2", "tan": "2+sqrt(2)", "domino": "2", "l-tromino": "1+1/sqrt(2)", "t-tetromino": "8/5", "x-pentomino": "sqrt(2)",
          "semicircle": "2", "quarter-circle": "1+sqrt(2)"}


# The area of a free container is its value, times pi for an ellipse. The pieces that can fill it, and the area of their unit in AREAS.
FILLED = {"any-ellipse": {"quarter-circle": "1/4"}, "any-triangle": {"tan": "1/2", "triangle": "sqrt(3)/4"}}


def fills(case, value):
    """Is it plain that no smaller container can hold the pieces? They have exactly its area, or there is only one, and it or the
    container is a circle: its size is then measured, not searched."""
    piece, container = case["piece"], case["container"]
    if container in FREE:
        count, unit = AREAS[piece]
        if unit not in FILLED[container]:
            return False
        least = "%d*%s" % (case["n"] * count, FILLED[container][unit])
    elif case["n"] == 1 and "circle" in (piece, container) and piece != container:
        least = INSIDE[container] if piece == "circle" else AROUND[piece]
    else:
        (area, unit), (whole, other) = AREAS[piece], AREAS[container]
        if unit != other:
            return False
        least = "sqrt(%d/%d)" % (case["n"] * area, whole)
    return not is_truncated(value) and compare_values(value, least) == 0


# The pieces that are made of smaller ones, all of side 1: a domino is two squares, or four tans.
CUTS = {"square": {"tan": 2}, "domino": {"square": 2, "tan": 4}, "l-tromino": {"square": 3, "tan": 6}, "t-tetromino": {"square": 4, "tan": 8},
        "x-pentomino": {"square": 5, "tan": 10}, "hexagon": {"triangle": 6}, "circle": {"semicircle": 2, "quarter-circle": 4}, "semicircle": {"quarter-circle": 2}}


MAX_SPACE = 10  # times the area of the pieces: the loosest record that a source has takes 3.5


def _area(shape):
    count, unit = AREAS[shape]
    k = {"triangle": 3, "pentagon": 5, "heptagon": 7, "octagon": 8}.get(unit)
    return count * (0.5 if unit == "tan" else math.pi / 4 if unit == "quarter-circle" else k / (4 * math.tan(math.pi / k)))


def area_side(case, times=1):
    """The side, in double precision, of the container that has so many times the area of the pieces."""
    if case["container"] in FREE:
        return times * case["n"] * _area(case["piece"]) / (math.pi if case["container"] == "any-ellipse" else 1)
    return math.sqrt(times * case["n"] * _area(case["piece"]) / _area(case["container"]))


def beats_area(case, bound):
    """No container is smaller than its pieces: a lower bound must say more than that."""
    return compare_values(bound, ("num", Fraction(area_side(case)) + ROUNDED_CERTIFICATE_GAP)) == 1


def _tree(op, a, b):
    # A list and not a tuple, which numbers.py would unpack in its messages.
    return [op, a, b]


def certificate_side(cert):
    """The side in piece units, side / unit, as a syntax tree: as a string it may
    be longer than numbers.parse accepts."""
    return _tree("/", parse(cert["side"]), parse(cert.get("unit", "1")))


def proved_value(cert):
    """The value side / unit, as an expression."""
    side, unit = (" ".join(cert.get(key, "1").split()) for key in ("side", "unit"))
    if parse(unit) == ("num", 1):
        return side

    def factor(s):
        return s if s.replace(".", "", 1).isdigit() else "(%s)" % s

    return "%s/%s" % (factor(side), factor(unit))


def side_against(side, value):
    """Where the side of a certificate stands against the value of an entry:
    "below" or "above"; or, when it ties to the value, "exact", "digits" (inside
    the published digits) or "rounded". None if it could not be decided."""
    if is_truncated(value):
        lower, upper = parse_published(value)
        if compare_values(side, ("num", lower)) == -1:
            return "below"
        return "digits" if compare_values(side, ("num", upper)) == -1 else "above"
    c = compare_values(side, value)
    if c != 1:
        return {-1: "below", 0: "exact"}.get(c)
    c = compare_values(side, _tree("+", parse(value), ("num", ROUNDED_CERTIFICATE_GAP)))
    return {-1: "rounded", 0: "above", 1: "above"}.get(c)


# ----------------------------------------------------------------------------
# entries


def check_keys(rep, where, obj, allowed):
    extra = set(obj) - set(allowed)
    if extra:
        rep.error(where, "unknown keys: %s" % ascii(", ".join(sorted(extra)))[1:-1][:200])


def link_host(url):
    """The host of a link that may be published, or None if it may not."""
    if not isinstance(url, str) or len(url) > MAX_LINK or " " in url or not url.isprintable():
        return None
    m = LINK.fullmatch(url)
    return m.group(1).lower() if m and int(m.group(2) or 0) < 65536 else None


def check_link(rep, where, url):
    if link_host(url) is None:
        rep.error(where, "url must be an https link of at most %d characters, without spaces or "
                         "user:password@, to a host such as arxiv.org" % MAX_LINK)


def is_name(text):
    """A name that may be published: on one line, with something to see, and no
    character that hides or reorders text (controls, direction marks...), nor a pile
    of accents that would cover what is around it."""
    if not isinstance(text, str):
        return False
    kinds = [unicodedata.category(c) for c in text if c not in JOINERS]
    return (any(k[0] in "LNPS" for k in kinds) and not any(k in ("Cc", "Cf", "Co", "Cs", "Zl", "Zp") for k in kinds)
            and not any(c in text for c in BLANKS) and "MMMMM" not in "".join(unicodedata.category(c)[0] for c in text))


def _check_source(rep, where, src):
    if not isinstance(src, dict) or not isinstance(src.get("name"), str) or not src["name"].strip():
        rep.error(where, "a source is an object with at least a name")
        return
    if src.get("url") is not None:
        check_link(rep, where, src["url"])
    check_keys(rep, where, src, ("name", "url", "license", "id", "accessed", "note"))


def _check_credit(rep, where, credit, *more_keys):
    if not isinstance(credit, dict) or not is_name(credit.get("name")):
        rep.error(where, "a credit is an object with a name, on one line and without hidden characters")
        return
    check_keys(rep, where, credit, ("name", "date", "sources") + more_keys)
    if "from" in credit and "lean" in credit:
        rep.error(where, "a proof about another case has its certificate there")
    if "lean" in credit:
        proof = credit["lean"]
        if not (isinstance(proof, dict) and set(proof) == {"sha256", "bytes"} and isinstance(proof["sha256"], str)
                and SHA256.fullmatch(proof["sha256"]) and type(proof["bytes"]) is int and proof["bytes"] > 0):
            rep.error(where, "lean is {sha256, bytes} of a certified proof")
    sources = credit.get("sources", [])
    if not isinstance(sources, list):
        rep.error(where, "sources must be a list")
        return
    for k, src in enumerate(sources):
        _check_source(rep, "%s source %d" % (where, k + 1), src)
    date = credit.get("date")
    if date is not None and not (isinstance(date, str) and DATE.match(date)):
        rep.error(where, "date must be YYYY, YYYY-MM or YYYY-MM-DD")
    if credit.get("ai", True) is not True:
        rep.error(where, "ai is true or left out")


def _check_proof(rep, where, credit, case, *more_keys):
    """The credit of a proof, or of a bound. The site has a link beside each of them."""
    _check_credit(rep, where, credit, "ai", "lean", "from", "through", *more_keys)
    if isinstance(credit, dict):
        _check_from(rep, where, credit, case)
    if rep.ok and not any(source.get("url") for source in credit.get("sources", [])):
        rep.error(where, "a proof has a source with a url: its publication, or else a page that says whose it is")


def check_lower_bound(rep, where, bound, best=None):
    """A lower bound is a positive exact number, not above the value of the best
    entry, nor above the side of its certificate."""
    if not isinstance(bound, str) or not (len(bound) <= MAX_BOUND and bound.isascii() and bound.isprintable()):
        rep.error(where, "a bound is a string such as \"15/2\", of at most %d characters" % MAX_BOUND)
        return
    try:
        parse(bound)  # refuses "7.5+", which is for best values only
        if compare_values(bound, "0") != 1:
            rep.error(where, "a bound must be positive")
        elif not keeps_its_value(bound, float(sum(enclose_expression(bound, 1024)) / 2)):
            rep.error(where, "the bound is lost to rounding in double precision; write it in a simpler form")
        elif best is not None and compare_values(bound, best["value"]) == 1:
            rep.error(where, "the lower bound %s is above the record %s" % (bound, best["value"]))
        elif best is not None and best.get("certificate") and compare_values(bound, certificate_side(best["certificate"])) == 1:
            rep.error(where, "the lower bound %s is above the side of the packing on file" % bound)
    except (ValueError, ArithmeticError) as e:
        rep.error(where, str(e))


def _check_from(rep, where, credit, case):
    through = credit.get("through", [])
    if "through" in credit and not ("from" in credit and isinstance(through, list) and through):
        rep.error(where, "through goes with from: the packings that lead from that case to this one")
    elif "from" in credit:
        for other in [credit["from"], *through]:
            check_case(rep, other)
        if credit["from"] == case:
            rep.error(where, "from is another case, the one that this proof is about")


def _check_entry(rep, where, entry, case, fits):
    if not isinstance(entry, dict):
        rep.error(where, "an entry is a JSON object")
        return
    check_keys(rep, where, entry, ("value", "published", "trivial", "unnamed", "found", "proved", "fills", "sources", "certificate", "note"))
    value = entry.get("value")
    try:
        if is_truncated(value):
            parse_published(value)
        else:
            parse(value)
        if value_interval(value)[0] <= 0:
            raise ValueError("it must be positive")
    except (ParseError, ValueError, ZeroDivisionError) as e:
        rep.error(where, "value: %s" % e)
        return
    published = entry.get("published")
    if published is not None:
        if is_truncated(value):
            rep.error(where, "published goes with the value of a certificate or with an exact value")
        elif not is_exact(value) and not is_truncated(published):
            rep.error(where, "published must end in + beside a decimal value")
        else:
            try:
                ok = check_published(value, published)
            except ParseError as e:
                rep.error(where, str(e))
            else:
                if ok is not True:
                    rep.error(where, "value %s does not match the published %s" % (value, published))
    if "found" in entry:
        _check_credit(rep, where + " found", entry["found"], "ai")
    if "proved" in entry:
        _check_proof(rep, where + " proved", entry["proved"], case)
    said = {"trivial", "unnamed", "found"} & set(entry)
    if any(entry.get(key, True) is not True for key in ("trivial", "unnamed")):
        rep.error(where, "trivial and unnamed are true or left out")
    elif "trivial" in said and "found" in said:
        rep.error(where, "nobody is credited for a trivial packing")
    elif len(said) > 1:
        rep.error(where, "unnamed is for a packing without a finder that is not trivial")
    elif not said and "proved" not in entry:
        rep.error(where, "an entry says who found the packing, who proved it optimal, that it is trivial, or that its source names nobody")
    full = fills(case, value)
    if entry.get("fills", False) is not full:
        rep.error(where, "fills must be %s" % ("true: no smaller container can hold the pieces" if full else "left out: the container is not full"))
    sources = entry.get("sources")
    if not isinstance(sources, list) or not sources:
        rep.error(where, "sources must be a nonempty list")
    else:
        for k, src in enumerate(sources):
            _check_source(rep, "%s source %d" % (where, k + 1), src)
    if "note" in entry and not isinstance(entry["note"], str):
        rep.error(where, "note must be a string")
    cert = entry.get("certificate")
    if cert is None and not is_exact(value) and not is_truncated(value):
        rep.error(where, "a decimal value is the side of its coordinates, and there are none; digits published without coordinates end in +")
    if cert is not None:
        _check_entry_certificate(rep, where, cert, case, value, fits)


def _check_entry_certificate(rep, where, cert, case, value, fits):
    res = check_certificate(case, cert, fits)
    for e in res.errors:
        rep.error(where + " certificate", e)
    if not res.valid:
        return
    if cert.get("credit") is not None:
        _check_credit(rep, where + " certificate credit", cert["credit"], "ai")
    shown = "certificate side %.12g" % res.side
    if is_truncated(value):
        rep.error(where, "the value of a packing with coordinates is their side: write %s in published" % value)
        return
    tie = side_against(certificate_side(cert), value)
    if not is_exact(value) and tie != "exact":
        rep.error(where, "the decimal value %s must be the side of the coordinates; %s" % (value, shown))
        return
    if tie == "below":
        rep.error(where, "%s beats the value %s: update the value" % (shown, value))
    elif tie == "above":
        rep.error(where, "%s is too far above the value %s" % (shown, value))
    elif tie is None:
        rep.error(where, "cannot tie the %s to the value %s" % (shown, value))
    else:
        rep.notes.append("%s: %s" % (where, {"exact": "certificate realises the value exactly", "rounded": shown + " (rounded coordinates)"}[tie]))


# ----------------------------------------------------------------------------
# files


def check_case(rep, case):
    if not isinstance(case, dict) or set(case) != {"piece", "container", "n"}:
        rep.error("case", "case is {piece, container, n}")
        return False
    if case["piece"] not in PIECES or case["container"] not in CONTAINERS:
        rep.error("case", "unknown piece or container")
        return False
    n = case["n"]
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= MAX_PIECES:
        rep.error("case", "n must be an integer from 1 to %d" % MAX_PIECES)
        return False
    return True


def check_record(record, name="record", fits=False):
    """A whole record. fits: see check_certificate."""
    rep = Report(name)
    if not isinstance(record, dict) or record.get("format") != RECORD_FORMAT:
        rep.error("", "format must be %r" % RECORD_FORMAT)
        return rep
    check_keys(rep, "", record, ("format", "case", "best", "credits", "note"))
    case = record.get("case")
    if not check_case(rep, case):
        return rep
    best, credits = record.get("best"), record.get("credits", {})
    if "best" in record:
        _check_entry(rep, "best", best, case, fits)
    elif not isinstance(credits, dict) or not credits.get("lower_bound"):
        rep.error("best", "a record has a packing, a lower bound, or both")
    if not isinstance(credits, dict) or set(credits) - set(CREDIT_SLOTS):
        rep.error("credits", "credits may only have the slots %s" % ", ".join(CREDIT_SLOTS))
    else:
        for slot, credit in credits.items():
            if credit is None:
                continue
            where = "credits %s" % slot
            _check_proof(rep, where, credit, case, *(["value"] if slot == "lower_bound" else []))
            if slot == "lower_bound" and rep.ok:
                check_lower_bound(rep, where, credit.get("value"), best)
                if rep.ok and not beats_area(case, credit["value"]):
                    rep.error(where, "the areas alone give this bound")
                if rep.ok and best and "proved" in best:
                    rep.error(where, "the best entry is proved optimal: a bound says nothing more")
            if slot == "best_proof" and "proved" not in (best if isinstance(best, dict) else {}):
                rep.error(where, "the best entry does not say who proved it optimal")
    return rep


def check_submission(sub, name="submission"):
    """A deposit: a case and a certificate. Reports the side it proves."""
    rep = Report(name)
    if not isinstance(sub, dict) or sub.get("format") != SUBMISSION_FORMAT:
        rep.error("", "format must be %r" % SUBMISSION_FORMAT)
        return rep, None
    check_keys(rep, "", sub, ("format", "case", "certificate", "comment", "tightened"))
    if sub.get("tightened", True) is not True:
        rep.error("", "tightened is true or left out")
    if not check_case(rep, sub.get("case")):
        return rep, None
    res = check_certificate(sub["case"], sub.get("certificate"))
    for e in res.errors:
        rep.error("certificate", e)
    if res.valid:
        cert = sub["certificate"]
        try:
            parse(proved_value(cert))
        except ParseError as e:
            rep.error("certificate", "side / unit: %s" % e)
        for where, holder, key in (("comment", sub, "comment"), ("certificate note", cert, "note")):
            if key in holder and not isinstance(holder[key], str):
                rep.error(where, "%s must be a text" % key)
        if "credit" in cert:
            _check_credit(rep, "certificate credit", cert["credit"], "ai")
        # For a case without a record: anything would be the first one.
        case = sub["case"]
        if res.side > area_side(case, MAX_SPACE):
            rep.error("certificate", "the container has more than %d times the area of the pieces: send a tighter packing" % MAX_SPACE)
    if rep.ok:
        rep.notes.append("valid: container side %.12g" % res.side)
    return rep, (res.side if rep.ok else None)


def check_families(doc, name="families.json"):
    rep = Report(name)
    if not isinstance(doc, dict) or doc.get("format") != FAMILIES_FORMAT:
        rep.error("", "format must be %r" % FAMILIES_FORMAT)
        return rep
    n_max = doc.get("n_max")
    if not isinstance(n_max, int) or isinstance(n_max, bool) or not 1 <= n_max <= MAX_PIECES:
        rep.error("n_max", "n_max must be an integer from 1 to %d" % MAX_PIECES)
    seen = set()
    for f in doc.get("families", []):
        fid = f.get("id")
        if fid in seen:
            rep.error(fid, "duplicate family")
        seen.add(fid)
        if f.get("piece") not in PIECES or f.get("container") not in CONTAINERS:
            rep.error(fid, "unknown piece or container")
        if not isinstance(f.get("logo_n"), int):
            rep.error(fid, "logo_n must be an integer")
    return rep


def record_path(data, case):
    """Where the record of a case is in the folder data (a Path), or will be if
    it has none yet. None for a case that the families file does not cover."""
    doc = json.loads((data / "families.json").read_text(encoding="utf-8"))
    for f in doc["families"]:
        if (f["piece"], f["container"]) == (case["piece"], case["container"]) and case["n"] <= doc["n_max"]:
            return data / "records" / f["id"] / ("%d.json" % case["n"])
    return None


# ----------------------------------------------------------------------------
# writing JSON the way the data files are written


def dumps(obj):
    """JSON with two-space indentation, each placement on one line."""

    def enc(o, ind):
        pad, inner = "  " * ind, "  " * (ind + 1)
        if isinstance(o, dict):
            if not o:
                return "{}"
            flat = all(not isinstance(v, (dict, list)) for v in o.values())
            if flat and len(o) <= 4 and ind >= 3:
                return "{" + ", ".join("%s: %s" % (json.dumps(k), json.dumps(v, ensure_ascii=False)) for k, v in o.items()) + "}"
            return "{\n" + ",\n".join("%s%s: %s" % (inner, json.dumps(k), enc(v, ind + 1)) for k, v in o.items()) + "\n" + pad + "}"
        if isinstance(o, list):
            if not o:
                return "[]"
            return "[\n" + ",\n".join(inner + enc(v, ind + 1) for v in o) + "\n" + pad + "]"
        return json.dumps(o, ensure_ascii=False)

    return enc(obj, 0) + "\n"
