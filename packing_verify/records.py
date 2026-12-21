"""Record files: one case (piece, container, n), its best known value, its
history, and the coordinates when they are known. See FORMAT.md."""

from __future__ import annotations

import json
import re
from fractions import Fraction

from .numbers import MAX_BITS, NotInFieldError, ParseError, enclose_expression, evaluate, parse, parse_published
from .shapes import CONTAINERS, PIECES
from .verify import check_certificate

RECORD_FORMAT = "packing-arena-record-1"
SUBMISSION_FORMAT = "packing-arena-submission-1"
FAMILIES_FORMAT = "packing-arena-families-1"

STATUSES = ("trivial", "found", "proved")
CREDIT_SLOTS = ("arrangement", "proof_idea", "first_lean_proof", "shortest_lean_proof", "regularization", "lower_bound")
DATE = re.compile(r"^\d{4}(-(0[1-9]|1[0-2])(-(0[1-9]|[12]\d|3[01]))?)?$")

# A certificate attached to an exact value that it does not reach exactly (its
# coordinates were rounded) must stay within this distance of it. This is not a
# tolerance of the packing check, which is exact: it only ties a rounded
# certificate to the value it illustrates.
ROUNDED_CERTIFICATE_GAP = Fraction(1, 10 ** 6)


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


def value_interval(value, bits=64):
    """Rationals (lo, hi) with lo <= value <= hi (or < hi for a truncated value)."""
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


def compare_values(a, b):
    """-1, 0 or 1 when a < b, a and b may be equal, a > b; None if unknown."""

    def test(bits):
        al, ah = value_interval(a, bits)
        bl, bh = value_interval(b, bits)
        if ah < bl or (is_truncated(a) and ah <= bl):
            return -1
        if bh < al or (is_truncated(b) and bh <= al):
            return 1
        if al == ah == bl == bh:
            return 0
        return None

    return _prove(test)


# ----------------------------------------------------------------------------
# entries


def _check_source(rep, where, src):
    if not isinstance(src, dict) or not isinstance(src.get("name"), str) or not src["name"].strip():
        rep.error(where, "a source is an object with at least a name")
        return
    url = src.get("url")
    if url is not None and not (isinstance(url, str) and url.startswith("https://")):
        rep.error(where, "source url must start with https://")
    extra = set(src) - {"name", "url", "license", "id", "accessed", "note"}
    if extra:
        rep.error(where, "unknown source keys: %s" % ", ".join(sorted(extra)))


def _check_entry(rep, where, entry, case, with_certificate=True):
    if not isinstance(entry, dict):
        rep.error(where, "an entry is a JSON object")
        return
    extra = set(entry) - {"value", "published", "status", "holder", "date", "sources", "certificate", "note"}
    if extra:
        rep.error(where, "unknown keys: %s" % ", ".join(sorted(extra)))
    value = entry.get("value")
    try:
        if is_truncated(value):
            parse_published(value)
        else:
            parse(value)
            value_interval(value)
    except (ParseError, ValueError, ZeroDivisionError) as e:
        rep.error(where, "value: %s" % e)
        return
    published = entry.get("published")
    if published is not None:
        if is_truncated(value):
            rep.error(where, "published is only for exact values")
        else:
            try:
                ok = check_published(value, published)
            except ParseError as e:
                rep.error(where, str(e))
            else:
                if ok is not True:
                    rep.error(where, "value %s does not match the published %s" % (value, published))
    status = entry.get("status")
    if status not in STATUSES:
        rep.error(where, "status must be one of %s" % ", ".join(STATUSES))
    holder = entry.get("holder")
    if holder is not None and not (isinstance(holder, str) and holder.strip()):
        rep.error(where, "holder must be a name or null")
    if holder is None and status != "trivial":
        rep.error(where, "only a trivial value may have no holder")
    date = entry.get("date")
    if date is not None and not (isinstance(date, str) and DATE.match(date)):
        rep.error(where, "date must be YYYY, YYYY-MM or YYYY-MM-DD")
    sources = entry.get("sources")
    if not isinstance(sources, list) or not sources:
        rep.error(where, "sources must be a nonempty list")
    else:
        for k, src in enumerate(sources):
            _check_source(rep, "%s source %d" % (where, k + 1), src)
    if "note" in entry and not isinstance(entry["note"], str):
        rep.error(where, "note must be a string")
    cert = entry.get("certificate")
    if cert is not None:
        if not with_certificate:
            rep.error(where, "certificate not allowed here")
            return
        _check_entry_certificate(rep, where, cert, case, value)


def _check_entry_certificate(rep, where, cert, case, value):
    res = check_certificate(case, cert)
    for e in res.errors:
        rep.error(where + " certificate", e)
    if not res.valid:
        return
    credit = cert.get("credit")
    if credit is not None:
        if not isinstance(credit, dict) or not isinstance(credit.get("name"), str):
            rep.error(where, "certificate credit must be an object with a name")
        else:
            for k, src in enumerate(credit.get("sources", [])):
                _check_source(rep, "%s certificate credit source %d" % (where, k + 1), src)
    side = res.side
    if is_truncated(value):
        lower, upper = parse_published(value)

        def test(bits):
            lo, hi = side.enclose(bits)
            if lower <= lo and hi < upper:
                return True
            if hi < lower or lo >= upper:
                return False
            return None

        if _prove(test) is not True:
            rep.error(where, "certificate side %.12g does not match the value %s" % (float(side), value))
        else:
            rep.notes.append("%s: certificate side %.12g, within the published digits" % (where, float(side)))
        return
    try:
        exact = evaluate(value, res.field)
    except NotInFieldError:
        exact = None
    if exact is not None:
        gap = side - exact
        sign = gap.sign()
        if sign < 0:
            rep.error(where, "the certificate (side %.12g) beats the value %s: update the value" % (float(side), value))
            return
        if sign == 0:
            rep.notes.append("%s: certificate realises the value exactly" % where)
            return
        if gap.enclose()[1] >= ROUNDED_CERTIFICATE_GAP:
            rep.error(where, "certificate side %.12g is too far above the value %s" % (float(side), value))
            return
        rep.notes.append("%s: certificate side %.12g (rounded coordinates)" % (where, float(side)))
        return

    def test(bits):
        lo, hi = side.enclose(bits)
        vlo, vhi = enclose_expression(value, bits)
        if hi < vlo:
            return False
        if lo > vhi:
            return hi - vlo < ROUNDED_CERTIFICATE_GAP
        return None

    if _prove(test) is not True:
        rep.error(where, "cannot tie the certificate (side %.12g) to the value %s" % (float(side), value))


# ----------------------------------------------------------------------------
# files


def _check_case(rep, case):
    if not isinstance(case, dict) or set(case) != {"piece", "container", "n"}:
        rep.error("case", "case is {piece, container, n}")
        return False
    if case["piece"] not in PIECES or case["container"] not in CONTAINERS:
        rep.error("case", "unknown piece or container")
        return False
    n = case["n"]
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        rep.error("case", "n must be a positive integer")
        return False
    return True


def check_record(record, name="record"):
    rep = Report(name)
    if not isinstance(record, dict) or record.get("format") != RECORD_FORMAT:
        rep.error("", "format must be %r" % RECORD_FORMAT)
        return rep
    extra = set(record) - {"format", "case", "best", "history", "credits", "note"}
    if extra:
        rep.error("", "unknown keys: %s" % ", ".join(sorted(extra)))
    case = record.get("case")
    if not _check_case(rep, case):
        return rep
    best = record.get("best")
    _check_entry(rep, "best", best, case)
    history = record.get("history", [])
    if not isinstance(history, list):
        rep.error("history", "history must be a list")
        history = []
    for k, h in enumerate(history):
        where = "history %d" % (k + 1)
        _check_entry(rep, where, h, case)
        if isinstance(h, dict) and isinstance(best, dict) and not rep.errors:
            c = compare_values(h.get("value"), best.get("value"))
            if c == -1:
                rep.error(where, "an older value is smaller than the best one")
    credits = record.get("credits", {})
    if not isinstance(credits, dict) or set(credits) - set(CREDIT_SLOTS):
        rep.error("credits", "credits may only have the slots %s" % ", ".join(CREDIT_SLOTS))
    else:
        for slot, v in credits.items():
            if v is not None and not (isinstance(v, dict) and isinstance(v.get("name"), str)):
                rep.error("credits", "%s must be null or an object with a name" % slot)
    return rep


def check_submission(sub, name="submission"):
    """A deposit: a case and a certificate. Reports the side it proves."""
    rep = Report(name)
    if not isinstance(sub, dict) or sub.get("format") != SUBMISSION_FORMAT:
        rep.error("", "format must be %r" % SUBMISSION_FORMAT)
        return rep, None
    extra = set(sub) - {"format", "case", "certificate", "comment"}
    if extra:
        rep.error("", "unknown keys: %s" % ", ".join(sorted(extra)))
    if not _check_case(rep, sub.get("case")):
        return rep, None
    res = check_certificate(sub["case"], sub.get("certificate"))
    for e in res.errors:
        rep.error("certificate", e)
    if res.valid:
        rep.notes.append("valid: container side %.12g" % float(res.side))
    return rep, (res.side if res.valid else None)


def check_families(doc, name="families.json"):
    rep = Report(name)
    if not isinstance(doc, dict) or doc.get("format") != FAMILIES_FORMAT:
        rep.error("", "format must be %r" % FAMILIES_FORMAT)
        return rep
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
