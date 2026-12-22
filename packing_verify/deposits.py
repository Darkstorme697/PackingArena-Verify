"""What a user deposits on the site: a packing (check_submission in records.py)
or a contribution, a link to a proof about one case. See FORMAT.md § 5."""

from __future__ import annotations

from fractions import Fraction

from . import certificates
from .numbers import UndecidedError, parse, parse_published
from .records import (ROUNDED_CERTIFICATE_GAP, Report, _tree, certificate_side, check_case, check_keys, check_link, check_lower_bound, check_submission,
                      compare_values, is_exact, is_name, is_truncated, known_digits, proved_value, side_against, value_interval)

CONTRIBUTION_FORMAT = "packing-arena-contribution-1"
KINDS = ("optimality", "lower_bound")
FINER = Fraction(1, 10 ** 9)
MAX_AUTHOR = 80
MAX_COMMENT = 1000


def check_contribution(doc, record=None, name="contribution"):
    """Is the contribution well-formed, and possible against the record of its
    case? With a certificate: is it about this contribution? Its signature is checked
    apart (certificates.check_signature). Without one, nothing is said about the proof."""
    rep = Report(name)
    if not isinstance(doc, dict) or doc.get("format") != CONTRIBUTION_FORMAT:
        rep.error("", "format must be %r" % CONTRIBUTION_FORMAT)
        return rep
    check_keys(rep, "", doc, ("format", "case", "kind", "value", "bound", "url", "certificate", "author", "comment"))
    if check_case(rep, doc.get("case")) and record is not None and doc["case"] != record["case"]:
        rep.error("case", "the record is about another case")
    best = None if record is None else record["best"]
    kind = doc.get("kind")
    if kind not in KINDS:
        rep.error("kind", "kind must be one of %s" % ", ".join(KINDS))
    else:
        own, other = ("value", "bound") if kind == "optimality" else ("bound", "value")
        if other in doc:
            rep.error(other, "a proof of kind %s has no %s" % (kind, other))
        if kind == "lower_bound":
            check_lower_bound(rep, own, doc.get(own), best)
        elif not isinstance(doc.get(own), str):
            rep.error(own, "value must be the record value that the proof is about, as a string")
        elif best is not None and doc[own] != best["value"]:
            rep.error(own, "the proof is about the value %s, and the record is now %s" % (ascii(doc[own])[1:-1][:80], best["value"]))
    check_link(rep, "url", doc.get("url"))
    if "author" in doc:
        author = doc["author"]
        if not is_name(author) or len(author) > MAX_AUTHOR:
            rep.error("author", "author must be a name of 1 to %d characters, on one line and without hidden characters" % MAX_AUTHOR)
    if "comment" in doc and not (isinstance(doc["comment"], str) and len(doc["comment"]) <= MAX_COMMENT):
        rep.error("comment", "comment must be a text of at most %d characters" % MAX_COMMENT)
    if rep.ok and "certificate" in doc:
        certificates.check_deposit(rep, doc)
    if rep.ok and record is not None:
        what = "optimality" if kind == "optimality" else "lower bound %s" % doc["bound"]
        rep.notes.append("%s, record %s" % (what, best["value"]))
    return rep


def outcome(submission, record):
    """What a valid packing would change in the record of its case:
    "record"       its side is smaller than the best value;
    "coordinates"  same value, and the record has no coordinates, or less precise ones;
    "known"        same value, and nothing new;
    "worse"        none of these.
    Sides that differ by less than ROUNDED_CERTIFICATE_GAP are the same value, and by less
    than FINER the same coordinates: whoever copies the packing of somebody else and
    gains a last digit gets no credit. When a source gives the first digits only, every side
    that has these digits is the same value: the person who found it may have had it."""
    rep, _side = check_submission(submission)
    if not rep.ok:
        raise ValueError("invalid submission: " + "; ".join(rep.errors))
    if submission["case"] != record["case"]:
        raise ValueError("the record is about another case")
    best = record["best"]
    side = certificate_side(submission["certificate"])
    against = side_against(side, best["value"])
    if against is None:
        raise UndecidedError("the side cannot be told from the value %s" % best["value"])
    if against == "above":
        return "worse"
    digits = known_digits(best)
    if digits:
        better = compare_values(side, ("num", parse_published(digits)[0])) == -1
    else:
        better = against == "below" and _shorter(side, parse(best["value"]))
    smaller = "record" if better else "coordinates"
    if "certificate" not in best:
        return smaller
    first = certificate_side(best["certificate"])
    if _shorter(side, first):
        return smaller
    if _shorter(first, side):
        return "worse"
    exact = against == "exact" and side_against(first, best["value"]) != "exact"
    return "coordinates" if exact or _shorter(side, first, FINER) else "known"


def useless_from(record):
    """A Fraction: from this side on, a packing is "known" or "worse" (see outcome). It is no
    more than 1e-9 above the smallest such side, so that few of them have to be verified."""
    best = record["best"]
    if "certificate" not in best:
        if is_truncated(best["value"]):
            return parse_published(best["value"])[1]
        return value_interval(best["value"])[1] + ROUNDED_CERTIFICATE_GAP
    first = certificate_side(best["certificate"])
    upper = value_interval(first)[1]
    # Below coordinates that are rounded, an exact form may still be the first one.
    rounded = is_exact(best["value"]) and proved_value(best["certificate"]) != best["value"] and side_against(first, best["value"]) != "exact"
    return upper if rounded else upper - FINER


def _shorter(a, b, gap=ROUNDED_CERTIFICATE_GAP):
    """Is the side a below the side b by more than what rounding explains?"""
    return compare_values(_tree("+", a, ("num", gap)), b) == -1
