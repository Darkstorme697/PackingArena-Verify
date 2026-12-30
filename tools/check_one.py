"""One deposit after the other, for tools/check_deposits.py: a program apart, that a deposit may crash or hold up.

Each line of stdin is a step, then the answer of the database, {"payload": ...}, which only this
program reads. A payload may be any JSON, even one that Python cannot read (a number of 5,000 digits, a very
deep nesting). Each line of stdout: [answer, null], or [null, what went wrong], or [null, null, what went wrong here, which is no fault
of the deposit].
"""

import json
import re
import sys
import traceback
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify import certificates  # noqa: E402
from packing_verify.deposits import CONTRIBUTION_FORMAT, check_contribution, outcome, useless_from  # noqa: E402
from packing_verify.records import check_submission, record_path  # noqa: E402
from packing_verify.rows import on_file  # noqa: E402

DATA = ROOT / "data"
AGAINST = {"record": "better than ", "coordinates": "equal to ", "known": "equal to ", "worse": "worse than "}


def report(rep, **more):
    # A message may quote a whole payload.
    return dict(more, errors=[e[:300] for e in rep.errors[:20]], notes=rep.notes)


def useless(deposit):
    """The value of the record, when this packing is not smaller."""
    # Only for plain numbers, as the database does: the verifier reads the other ones, with care.
    cert = deposit["certificate"]
    side, unit = (cert["side"], cert.get("unit", "1"))
    if deposit["format"] == CONTRIBUTION_FORMAT or not all(re.fullmatch(r"[0-9]{1,20}([.][0-9]{1,60})?", v) for v in (side, unit)):
        return None
    record = on_file(DATA, deposit["case"])
    if record and "best" in record and 0 < useless_from(record) * Fraction(unit) <= Fraction(side):
        return record["best"]["value"]


def check(deposit):
    if not isinstance(deposit, dict) or deposit.get("format") != CONTRIBUTION_FORMAT:
        rep, side = check_submission(deposit, "deposit")
        if rep.ok and record_path(DATA, deposit["case"]) is None:
            rep.error("case", "the site does not cover this case")
        return report(rep, side=None if side is None else "%.12g" % float(side))
    rep = check_contribution(deposit)
    if rep.ok:
        record = on_file(DATA, deposit["case"])
        if record is None:
            rep.error("case", "there is no record for this case")
        else:
            rep = check_contribution(deposit, record)
    return report(rep)


def compare(deposit):
    record = on_file(DATA, deposit["case"])
    if record is None or "best" not in record:
        return {"outcome": "first", "compared": "no record yet"}
    result = outcome(deposit, record, checked=True)
    return {"outcome": result, "compared": AGAINST[result] + record["best"]["value"]}


def signature(deposit):
    try:
        certificates.check_signature(deposit["certificate"])
    except certificates.Invalid as e:
        return {"errors": ["certificate: " + str(e)[:300]]}
    except certificates.Unavailable as e:
        return {"unavailable": str(e)[:300]}
    return {"errors": []}


STEPS = {"useless": useless, "check": check, "compare": compare, "signature": signature}

if __name__ == "__main__":
    for line in sys.stdin.buffer:
        step, _, row = line.partition(b" ")
        try:
            answer = json.dumps([STEPS[step.decode()](json.loads(row)["payload"]), None])
        except OSError as e:  # such as a file that this machine does not have
            answer = json.dumps([None, None, "%s: %s" % (type(e).__name__, e)])
        except Exception as e:
            answer = json.dumps([None, (traceback.format_exception_only(e)[-1].strip().splitlines() or ["no message"])[-1]])
        print(answer, flush=True)
