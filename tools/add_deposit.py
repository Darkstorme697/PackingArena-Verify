"""Turn a valid deposit into a change of its record file.

    python tools/add_deposit.py deposit.json [--data data]

deposit.json is written by the site, which publishes the deposits by itself, or by its review job:
{"id": 12, "created_at": "2026-12-21T...", "display_name": "...", "confirmed_names": ["..."],
 "payload": <submission or contribution file>}

A packing for a case without a record opens it, credited to display_name. The
others, by their outcome (packing_verify.deposits.outcome):
  * record: the deposit replaces the best entry, credited to display_name. A lower
    bound on file still holds and stays; the other credits were about the old
    value and are dropped.
    Refused when the value is proved optimal, or a proof is on file: one of the
    two is wrong;
  * coordinates: they are added to the best entry, or replace less precise ones,
    with their own credit. Who found the packing does not change;
  * known, worse: refused.
A contribution (a Lean proof), credited to the account of GitHub that has it, as its certificate says:
  * optimality: says who proved the best entry optimal, if the record still has the
    value that the proof is about. When somebody did already, it fills best_proof if it
    is shorter, or the first one with a certificate;
    Refused when it follows from the proof about another case: the shortest one is sent there;
  * lower_bound: fills lower_bound, if the best entry is not proved optimal and the bound is
    greater than the one on file, and than the one that the areas give, by more than
    ROUNDED_CERTIFICATE_GAP: one more digit of the same bound is not another one.
What the proofs say of other cases, now, goes to their records too (packing_verify/carry.py).
A name that the records already have is not published on the word of the depositor: the site
owner asks who it is, and adds the name to confirmed_names.
The certificate goes to data/certificates; one that the record no longer uses is deleted.
Its signature is checked first, as it was with the deposit and will be after each push:
    pip install --require-hashes -r requirements-certificates.txt
The credit and the note that a deposited certificate may hold are not published.

The new record file is checked as a whole before it is written. Exit status: 0 when the
deposit is in the record, 1 when it brings nothing, 3 when a person must look, 4 when it
could not be checked now.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify import certificates  # noqa: E402
from packing_verify.carry import Contradiction, carry, case_of, key_of, load, n_max, name_of  # noqa: E402
from packing_verify.deposits import CONTRIBUTION_FORMAT, check_contribution, outcome  # noqa: E402
from packing_verify.names import Credited  # noqa: E402
from packing_verify.numbers import parse  # noqa: E402
from packing_verify.records import (CREDIT_SLOTS, MAX_FILE_BYTES, RECORD_FORMAT, ROUNDED_CERTIFICATE_GAP, _tree, area_side, beats_area, certificate_side,  # noqa: E402
                                    check_record, check_submission, compare_values, dumps, fills, is_exact, is_name, known_digits, link_host,
                                    proved_value, record_path, side_against, write)


class Refused(Exception):
    """The deposit changes nothing."""


class Unclear(Refused):
    """Something is wrong, or a program cannot tell: a person must look."""


def public_name(deposit):
    name = (deposit.get("display_name") or "").strip()
    if not name:
        raise Refused("the depositor has no public name")
    if not is_name(name):
        raise Refused("the name of the account cannot be published (hidden characters): change it on the Account page, then send again")
    return name


def taken(name, otherwise):
    # The site knows these first words, up to the comma (its database, review_deposit.py, src/lib/held.ts).
    return Unclear("name already credited: %s. If it is yours, write to the contact address of the site to confirm it, "
                   "with the number of this submission. If not, %s" % (name, otherwise))


def is_proof(deposit):
    return deposit["payload"].get("format") == CONTRIBUTION_FORMAT


def check_name(deposit, data):
    """Would this deposit be credited to the name of somebody else?"""
    proof = is_proof(deposit)
    name = certificates.author(certificates.read(deposit["payload"]["certificate"])) if proof else public_name(deposit)
    if name in deposit.get("confirmed_names", []):
        return
    credited = Credited(data)
    if credited.has(name) and not (proof and credited.has_account(name)):
        raise taken(name, "withdraw it." if proof else "change the name of your account: this submission is then published under the new one.")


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


def first_record(deposit, credits):
    """credits: those of the case, which may have a lower bound without a packing."""
    payload = deposit["payload"]
    rep, _side = check_submission(payload)
    if not rep.ok:
        raise Refused("; ".join(rep.errors))
    name = public_name(deposit)
    best = best_entry(deposit, name)
    record = {"format": RECORD_FORMAT, "case": payload["case"], "best": best, "credits": credits}
    return record, "first record %s by %s" % (best["value"], name)


def merge_packing(record, deposit):
    case, best, credits = record["case"], record["best"], record["credits"]
    try:
        result = outcome(deposit["payload"], record)
    except ValueError as e:
        raise Refused(str(e)) from None
    except ArithmeticError as e:  # the side cannot be told from the value
        raise Unclear(str(e)) from None
    name = public_name(deposit)
    credit = {"name": name, "sources": [deposit_source(deposit)]}

    if result == "record":
        if "proved" in best:
            raise Unclear("better than %s, proved optimal by %s: one of the two is wrong" % (best["value"], best["proved"]["name"]))
        entry = best_entry(deposit, name)
        dropped = ["%s (%s)" % (slot, c["name"]) for slot, c in credits.items() if c and slot != "lower_bound"]
        what = "new record %s by %s, was %s" % (entry["value"], name, best["value"])
        if dropped:
            what += "; credits dropped: " + ", ".join(dropped)
        return dict(record, best=entry, credits={slot: c if slot == "lower_bound" else None for slot, c in credits.items()}), what

    if result == "worse":
        raise Refused("worse than %s" % best["value"])
    if result == "known":
        raise Refused("same value as %s, whose coordinates are on file" % best["value"])

    certificate = dict(certificate_of(deposit), credit=credit)
    what = "coordinates by %s for the value %s" % (name, best["value"])
    new = {k: v for k, v in best.items() if k not in ("certificate", "note")}
    against = side_against(certificate_side(certificate), best["value"])
    if against in ("below", "digits"):
        if "proved" in best and is_exact(best["value"]):  # by less than rounding explains
            raise Unclear("below %s, proved optimal by %s" % (best["value"], best["proved"]["name"]))
        new["value"], digits = proved_value(certificate), known_digits(best)
        new.pop("published", None)
        if digits:
            new["published"] = digits
        if fills(case, new["value"]):
            new["fills"] = True
        what += ", now %s" % new["value"]
    new["certificate"] = certificate
    if "note" in best:
        new["note"] = best["note"]
    return dict(record, best=new), what


def merge_contribution(record, deposit):
    payload, best, credits = deposit["payload"], record.get("best", {}), record["credits"]
    rep = check_contribution(payload, record)
    if not rep.ok:
        raise Refused("invalid contribution: " + "; ".join(rep.errors))
    claim = certificates.read(payload["certificate"])
    name, sources = certificates.author(claim), [{"name": "GitHub", "url": certificates.proof_url(claim)}]
    if "paper" in payload:
        sources.append({"name": link_host(payload["paper"]), "url": payload["paper"], "note": "paper proof"})
    credit = {"name": name, "date": claim["date"], "sources": sources, "lean": certificates.credit_of(claim)}
    if payload["kind"] == "optimality":
        if "fills" in best:
            raise Refused("no proof is needed: the pieces fill the container")
        if "from" in best.get("proved", {}):
            raise Refused("no proof is needed: it follows from the one about %s; a shorter one goes there" % name_of(best["proved"]["from"]))
        if "proved" in best:
            return merge_better_proof(record, credit)
        return dict(record, best=dict(best, proved=credit)), "proof that %s is optimal by %s" % (payload["value"], name)
    bound, on_file = payload["bound"], credits["lower_bound"]
    what = "lower bound %s by %s" % (bound, name)
    if "proved" in best or "fills" in best:
        raise Refused("no bound is needed: %s is already proved optimal" % best["value"])
    if not beats_area(record["case"], bound):
        raise Refused("no proof is needed: the areas alone give the bound %.8f, and %s is not greater by more than 0.000001" % (area_side(record["case"]), bound))
    if on_file:
        if compare_values(_tree("+", parse(on_file["value"]), ("num", ROUNDED_CERTIFICATE_GAP)), bound) != -1:
            raise Refused("the bound %s is not greater than %s, on file, by more than 0.000001" % (bound, on_file["value"]))
        what += ", was %s by %s" % (on_file["value"], on_file["name"])
    return dict(record, credits=dict(credits, lower_bound=dict(credit, value=bound))), what


def merge_better_proof(record, credit):
    """The best proof is the shortest Lean proof that passes."""
    best, credits = record["best"], record["credits"]
    old = credits["best_proof"] or best["proved"]
    if "lean" in old and credit["lean"]["bytes"] >= old["lean"]["bytes"]:
        raise Refused("without comments, this proof has %d bytes, and the one by %s has %d: it is not shorter"
                      % (credit["lean"]["bytes"], old["name"], old["lean"]["bytes"]))
    new = dict(credits, best_proof=credit)
    what = "best proof that %s is optimal by %s, was by %s" % (best["value"], credit["name"], old["name"])
    if credits["best_proof"]:
        if "lean" in old and not credits["first_lean_proof"]:
            new["first_lean_proof"] = old  # shorter proofs come, the first one stays
        else:
            what += "; credit dropped: best_proof (%s)" % old["name"]
    return dict(record, credits=new), what


def already_there(record, deposit):
    """Was this deposit published before? (The job that publishes may have stopped halfway.)"""
    if record is None:
        return False
    best, payload = record.get("best", {}), deposit["payload"]
    if not is_proof(deposit):
        holders = [best, best.get("certificate", {}).get("credit") or {}]
        return any(s.get("id") == deposit_source(deposit)["id"] for h in holders for s in h.get("sources", []))
    # One file may prove several statements, and another account may have a copy of it.
    claim = certificates.read(payload["certificate"])
    return any((c["lean"]["sha256"], kind, value, c["name"]) == (claim["proof"]["sha256"], claim["kind"], claim["value"], certificates.author(claim))
               for _where, c, kind, value in certificates.lean_credits(record))


def merge(record, deposit):
    """The new record and one line saying what changed. record: None when the case has none yet."""
    proof = is_proof(deposit)
    if proof and "certificate" not in deposit["payload"]:
        raise Refused("a proof is written in Lean, and sent with its certificate")
    if already_there(record, deposit):
        return record, "already there"
    if proof and record is None:
        raise Refused("there is no record for this case")
    if proof:
        new, what = merge_contribution(record, deposit)
    elif record is None or "best" not in record:
        new, what = first_record(deposit, record["credits"] if record else dict.fromkeys(CREDIT_SLOTS))
    else:
        new, what = merge_packing(record, deposit)
    rep = check_record(new)
    if not rep.ok:
        raise Unclear("; ".join(rep.errors))
    return new, what


def with_others(new, data):
    """{path: record}: the new record, and the other ones of which the proofs say something else now, None when nothing is left."""
    key = key_of(new["case"])
    try:
        changed = {key: new, **carry({**load(data), key: new}, n_max(data))}
    except Contradiction as e:
        raise Unclear("%s: one of the two is wrong" % e) from None
    for record in filter(None, changed.values()):
        rep = check_record(record)
        if not rep.ok:
            raise Unclear("; ".join(rep.errors))
    return {record_path(data, case_of(k)): r for k, r in changed.items()}


def main(argv=None):
    ap = argparse.ArgumentParser(description="Turn a valid deposit into a change of its record file.")
    ap.add_argument("deposit", type=Path)
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    args = ap.parse_args(argv)
    deposit = json.loads(args.deposit.read_text(encoding="utf-8"))
    try:
        path = record_path(args.data, deposit["payload"]["case"])
        if path is None:
            raise Refused("the site does not cover this case")
        record = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else None
        new, what = merge(record, deposit)
        signed = deposit["payload"]["certificate"] if is_proof(deposit) else None
        if signed:
            certificates.check_signature(signed)
        changed = with_others(new, args.data)
        size = max(len(dumps(r).encode("utf-8")) for r in changed.values() if r)
        if size > MAX_FILE_BYTES:
            raise Refused("the record file would have %d bytes, more than %d" % (size, MAX_FILE_BYTES))
        if new is not record:
            check_name(deposit, args.data)
    except (Refused, certificates.Invalid, certificates.Unavailable) as e:
        print("nothing changed: %s" % e)
        return 3 if isinstance(e, Unclear) else 4 if isinstance(e, certificates.Unavailable) else 1
    for p, r in changed.items():
        write(p, r)
    folder = args.data / "certificates"
    if signed:
        claim = certificates.read(signed)
        folder.mkdir(exist_ok=True)
        kept = folder / certificates.file_name(claim["case"], claim["kind"], claim["proof"]["sha256"])
        if new is not record or not kept.exists():  # sent again, it may name another run than the record
            kept.write_text(dumps(signed), encoding="utf-8", newline="\n")
    before, after = ({certificates.file_name(new["case"], kind, credit["lean"]["sha256"]) for _where, credit, kind, _value in certificates.lean_credits(r)}
                     if r else set() for r in (record, new))
    for name in before - after:
        (folder / name).unlink(missing_ok=True)
    others = ["%s/%s" % (p.parent.name, p.stem) for p in changed if p != path]
    print("%s: %s%s" % (path.relative_to(args.data).as_posix(), what, "; also changes %d other record(s), such as %s" % (len(others), others[0]) if others else ""))
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")  # a name may not fit the encoding of the console
    sys.exit(main())
