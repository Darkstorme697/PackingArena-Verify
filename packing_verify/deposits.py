"""What a user deposits on the site: a packing (check_submission in records.py)
or a contribution, a Lean proof about one case. See FORMAT.md § 5."""

from __future__ import annotations

from fractions import Fraction

from . import certificates
from .numbers import UndecidedError, parse, parse_published
from .records import (ROUNDED_CERTIFICATE_GAP, Report, _tree, certificate_side, check_case, check_keys, check_link, check_lower_bound, check_submission,
                      compare_values, is_exact, is_truncated, known_digits, proved_value, side_against, value_interval)

CONTRIBUTION_FORMAT = "packing-arena-contribution-1"
KINDS = ("optimality", "lower_bound")
FINER = Fraction(1, 10 ** 9)


def check_contribution(doc, record=None, name="contribution"):
    """Is the contribution well-formed, possible against the record of its case, and is its
    certificate about it? The signature is checked apart (certificates.check_signature)."""
    rep = Report(name)
    if not isinstance(doc, dict) or doc.get("format") != CONTRIBUTION_FORMAT:
        rep.error("", "format must be %r" % CONTRIBUTION_FORMAT)
        return rep
    check_keys(rep, "", doc, ("format", "case", "kind", "value", "bound", "certificate", "paper"))
    if check_case(rep, doc.get("case")) and record is not None and doc["case"] != record["case"]:
        rep.error("case", "the record is about another case")
    best = None if record is None else record.get("best")
    if best is not None and "fills" in best:
        rep.error("", "no proof is needed: the pieces fill the container")
        return rep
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
        elif record is not None and best is None:
            rep.error(own, "there is no packing on file for this case")
        elif best is not None and doc[own] != best["value"]:
            rep.error(own, "the proof is about the value %s, and the record is now %s" % (ascii(doc[own])[1:-1][:80], best["value"]))
    if "paper" in doc:
        check_link(rep, "paper", doc["paper"])
    if "certificate" not in doc:
        rep.error("certificate", "a proof is written in Lean, and sent with its certificate (lean/README.md)")
    elif rep.ok:
        certificates.check_deposit(rep, doc)
    if rep.ok and record is not None:
        what = "optimality" if kind == "optimality" else "lower bound %s" % doc["bound"]
        rep.notes.append("%s, record %s" % (what, best["value"] if best else "without a packing"))
    return rep


def outcome(submission, record, checked=False):
    """What a valid packing would change in the record of its case:
    "record"       its side is smaller than the best value;
    "coordinates"  same value, and the record has no coordinates, or less precise ones;
    "known"        same value, and nothing new;
    "worse"        none of these.
    Smaller is smaller, by however little: FINER only covers the last decimals of coordinates
    that are written with twelve of them, so that copying a packing never earns its record.
    Without coordinates, or with those of somebody else, only the digits D+ are known of what the
    finder reached: a side below D is smaller than all that they can mean, and one that has these
    digits is the same value.
    checked: with check_submission, just before."""
    if not checked:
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
    digits = known_digits(best) if "credit" in best.get("certificate", {}) else None
    if digits or is_truncated(best["value"]):
        better = side_against(side, digits or best["value"]) == "below"
    else:
        better = against == "below" and _shorter(side, parse(best["value"]), FINER)
    smaller = "record" if better else "coordinates"
    if "certificate" not in best:
        return smaller
    first = certificate_side(best["certificate"])
    if _shorter(side, first, FINER):
        return smaller
    if _shorter(first, side):
        return "worse"
    exact = against == "exact" and side_against(first, best["value"]) != "exact"
    return "coordinates" if exact else "known"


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
