"""What a user deposits on the site: a packing (check_submission in records.py)
or a contribution, a link to a proof about one case. See FORMAT.md § 5."""

from __future__ import annotations

from . import certificates
from .numbers import UndecidedError
from .records import (Report, certificate_side, check_case, check_keys, check_link, check_lower_bound, check_submission,
                      compare_values, is_name, side_against)

CONTRIBUTION_FORMAT = "packing-arena-contribution-1"
KINDS = ("optimality", "lower_bound")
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
    "coordinates"  same value, and the record has no certificate or a larger one;
    "simpler"      same value, and no better than the certificate on file: a
                   candidate for a simpler arrangement, which a person judges;
    "worse"        none of these."""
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
    if against == "below":
        return "record"
    if against == "above":
        return "worse"
    on_file = best.get("certificate")
    if on_file is None or compare_values(side, certificate_side(on_file)) == -1:
        return "coordinates"
    return "simpler"
