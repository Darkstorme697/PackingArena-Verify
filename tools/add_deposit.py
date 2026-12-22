"""Turn a reviewed deposit into a change of its record file.

    python tools/add_deposit.py deposit.json [--simpler] [--better] [--data data]

deposit.json is written by the review job of the site:
{"id": 12, "created_at": "2026-12-21T...", "display_name": "...", "payload": <submission or contribution file>}

A packing for a case without a record opens it, credited to display_name. The
others, by their outcome (packing_verify.deposits.outcome):
  * record: the deposit replaces the best entry, credited to display_name. A lower
    bound on file still holds and stays; the other credits were about the old
    value and are dropped.
    Refused when the value is proved optimal, or a proof is on file: one of the
    two is wrong;
  * coordinates: they are added to the best entry, or replace less precise ones,
    with their own credit;
  * simpler: refused, unless --simpler says that the arrangement is judged
    simpler. It then replaces the coordinates and gets the regularization credit;
  * worse: refused.
A contribution (a link to a proof), credited to its author or to display_name:
  * optimality: says who proved the best entry optimal, if the record still has the
    value that the proof is about. When somebody did already, it fills best_proof if it
    is better. A certified Lean proof is better than one that is not, and than a longer
    one. Without a certificate, --better says that this proof is judged better, and
    nothing is better than a certified one;
  * lower_bound: fills lower_bound, if it is greater than the bound on file.
The certificate goes to data/certificates; one that the record no longer uses is deleted.
Its signature is checked first, as it was with the deposit and will be after each push:
    pip install --require-hashes -r requirements-certificates.txt
The credit and the note that a deposited certificate may hold are not published.

The new record file is checked as a whole before it is written.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify import certificates  # noqa: E402
from packing_verify.deposits import CONTRIBUTION_FORMAT, check_contribution, outcome  # noqa: E402
from packing_verify.records import (CREDIT_SLOTS, MAX_FILE_BYTES, RECORD_FORMAT, check_record, check_submission,  # noqa: E402
                                    compare_values, dumps, fills, link_host, proved_value, record_path)


class Refused(Exception):
    pass


def public_name(deposit):
    name = (deposit.get("display_name") or "").strip()
    if not name:
        raise Refused("the depositor has no public name")
    return name


def deposit_source(deposit):
    return {"name": "Packing Arena", "id": "deposit-%d" % deposit["id"], "license": "CC BY 4.0"}


def certificate_of(deposit):
    return {k: v for k, v in deposit["payload"]["certificate"].items() if k not in ("credit", "note")}


def best_entry(deposit, name):
    """The packing as the best entry of its case."""
    certificate = certificate_of(deposit)
    value = proved_value(certificate)
    return {"value": value, "found": {"name": name, "date": deposit["created_at"][:10]},
            **({"fills": True} if fills(deposit["payload"]["case"], value) else {}),
            "sources": [deposit_source(deposit)], "certificate": certificate}


def first_record(deposit):
    payload = deposit["payload"]
    rep, _side = check_submission(payload)
    if not rep.ok:
        raise Refused("; ".join(rep.errors))
    name = public_name(deposit)
    best = best_entry(deposit, name)
    record = {"format": RECORD_FORMAT, "case": payload["case"], "best": best, "credits": dict.fromkeys(CREDIT_SLOTS)}
    return record, "first record %s by %s" % (best["value"], name)


def merge_packing(record, deposit, simpler):
    best, credits = record["best"], record["credits"]
    try:
        result = outcome(deposit["payload"], record)
    except (ValueError, ArithmeticError) as e:  # ArithmeticError: the side cannot be told from the value
        raise Refused(str(e)) from None
    name = public_name(deposit)
    credit = {"name": name, "sources": [deposit_source(deposit)]}

    if result == "record":
        if "proved" in best:
            raise Refused("better than %s, proved optimal by %s: one of the two is wrong" % (best["value"], best["proved"]["name"]))
        entry = best_entry(deposit, name)
        dropped = ["%s (%s)" % (slot, c["name"]) for slot, c in credits.items() if c and slot != "lower_bound"]
        what = "new record %s by %s, was %s" % (entry["value"], name, best["value"])
        if dropped:
            what += "; credits dropped: " + ", ".join(dropped)
        return dict(record, best=entry, credits={slot: c if slot == "lower_bound" else None for slot, c in credits.items()}), what

    if result == "worse":
        raise Refused("worse than %s" % best["value"])
    if result == "simpler" and not simpler:
        raise Refused("same value as %s, which already has coordinates; if this arrangement is simpler, use --simpler" % best["value"])
    new = dict(record, best=dict(best, certificate=dict(certificate_of(deposit), credit=credit)))
    what = "coordinates by %s for the value %s" % (name, best["value"])
    if result == "simpler":
        new["credits"] = dict(credits, regularization=credit)
        what = "simpler arrangement by %s for the value %s" % (name, best["value"])
        if credits["regularization"]:
            what += "; credit replaced: regularization (%s)" % credits["regularization"]["name"]
    elif credits["regularization"]:
        what += "; credit kept: regularization (%s), whose coordinates are replaced" % credits["regularization"]["name"]
    return new, what


def merge_contribution(record, deposit, better):
    payload, best, credits = deposit["payload"], record["best"], record["credits"]
    rep = check_contribution(payload, record)
    if not rep.ok:
        raise Refused("invalid contribution: " + "; ".join(rep.errors))
    name = payload["author"].strip() if "author" in payload else public_name(deposit)
    credit = {"name": name, "sources": [{"name": link_host(payload["url"]), "url": payload["url"]}]}
    if "certificate" in payload:
        claim = certificates.read(payload["certificate"])
        credit.update(date=claim["date"], sources=[{"name": "GitHub", "url": payload["url"]}], lean=certificates.credit_of(claim))
    if payload["kind"] == "optimality":
        if "fills" in best:
            raise Refused("no proof is needed: the pieces fill the container")
        if "proved" in best:
            return merge_better_proof(record, credit, better)
        return dict(record, best=dict(best, proved=credit)), "proof that %s is optimal by %s" % (payload["value"], name)
    bound, on_file = payload["bound"], credits["lower_bound"]
    what = "lower bound %s by %s" % (bound, name)
    if on_file:
        if compare_values(bound, on_file["value"]) != 1:
            raise Refused("the bound %s is not greater than %s, on file" % (bound, on_file["value"]))
        what += ", was %s by %s" % (on_file["value"], on_file["name"])
    return dict(record, credits=dict(credits, lower_bound=dict(credit, value=bound))), what


def merge_better_proof(record, credit, better):
    """The best proof is the shortest Lean proof that passes; until there is one, a person judges."""
    best, credits = record["best"], record["credits"]
    old = credits["best_proof"] or best["proved"]
    if "lean" in old and "lean" not in credit:
        raise Refused("the proof by %s is checked by Lean: only a shorter one, certified, is better" % old["name"])
    if "lean" in old and credit["lean"]["bytes"] >= old["lean"]["bytes"]:
        raise Refused("this proof has %d bytes, and the one by %s has %d: it is not shorter"
                      % (credit["lean"]["bytes"], old["name"], old["lean"]["bytes"]))
    if "lean" not in credit and not better:
        raise Refused("a proof by %s is already on file; if this one is better, use --better" % old["name"])
    new = dict(credits, best_proof=credit)
    what = "best proof that %s is optimal by %s, was by %s" % (best["value"], credit["name"], old["name"])
    if credits["best_proof"]:
        if "lean" in old and not credits["first_lean_proof"]:
            new["first_lean_proof"] = old  # shorter proofs come, the first one stays
        else:
            what += "; credit dropped: best_proof (%s)" % old["name"]
    return dict(record, credits=new), what


def merge(record, deposit, simpler=False, better=False):
    """The new record and one line saying what changed. record: None when the case has none yet."""
    proof = deposit["payload"].get("format") == CONTRIBUTION_FORMAT
    if record is None:
        if proof:
            raise Refused("there is no record for this case")
        new, what = first_record(deposit)
    elif proof:
        new, what = merge_contribution(record, deposit, better)
    else:
        new, what = merge_packing(record, deposit, simpler)
    rep = check_record(new)
    if not rep.ok:
        raise Refused("; ".join(rep.errors))
    return new, what


def main(argv=None):
    ap = argparse.ArgumentParser(description="Turn a reviewed deposit into a change of its record file.")
    ap.add_argument("deposit", type=Path)
    ap.add_argument("--simpler", action="store_true", help="the arrangement, of the same value, is judged simpler")
    ap.add_argument("--better", action="store_true", help="the proof is judged better than the one on file")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    args = ap.parse_args(argv)
    deposit = json.loads(args.deposit.read_text(encoding="utf-8"))
    try:
        path = record_path(args.data, deposit["payload"]["case"])
        if path is None:
            raise Refused("the site does not cover this case")
        record = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else None
        new, what = merge(record, deposit, args.simpler, args.better)
        signed = deposit["payload"]["certificate"] if deposit["payload"]["format"] == CONTRIBUTION_FORMAT and "certificate" in deposit["payload"] else None
        if signed:
            certificates.check_signature(signed)
        content = dumps(new).encode("utf-8")
        if len(content) > MAX_FILE_BYTES:
            raise Refused("the record file would have %d bytes, more than %d" % (len(content), MAX_FILE_BYTES))
    except (Refused, certificates.Invalid, certificates.Unavailable) as e:
        print("nothing changed: %s" % e)
        return 1
    path.write_bytes(content)
    folder = args.data / "certificates"
    if signed:
        claim = certificates.read(signed)
        folder.mkdir(exist_ok=True)
        kept = folder / certificates.file_name(claim["case"], claim["kind"], claim["proof"]["sha256"])
        kept.write_text(dumps(signed), encoding="utf-8", newline="\n")
    before, after = ({certificates.file_name(new["case"], kind, credit["lean"]["sha256"]) for _where, credit, kind, _value in certificates.lean_credits(r)}
                     if r else set() for r in (record, new))
    for name in before - after:
        (folder / name).unlink(missing_ok=True)
    print("%s: %s" % (path.relative_to(args.data).as_posix(), what))
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")  # a name may not fit the encoding of the console
    sys.exit(main())
