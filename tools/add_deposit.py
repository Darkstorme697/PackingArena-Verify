"""Turn valid deposits into changes of their record files.

    python tools/add_deposit.py deposit.json [--data data] [--seconds S]

deposit.json is written by publish_deposits.py, or by the site for its owner ("review deposit"):
{"id": 12, "created_at": "2026-12-21T...", "display_name": "...", "confirmed_names": ["..."],
 "payload": <submission or contribution file>}
or a list of them, each with its "user", added one after the other: the records are read once. It then
prints [[exit status, what is said], ...], in the same order. When they do not hold together, each half is added
alone, down to the deposit that is the cause. Those that are not checked after S seconds wait.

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
    value that the proof is about, and a bound has nothing more to say. When somebody did
    already, it fills best_proof if it is shorter, or the first one with a certificate;
    Refused when it follows from the proof about another case: the shortest one is sent there;
  * lower_bound: fills lower_bound, if the best entry is not proved optimal and the bound is
    greater than the one on file, and than the one that the areas give, by more than
    ROUNDED_CERTIFICATE_GAP: one more digit of the same bound is not another one.
What the proofs say of other cases, now, goes to their records too (packing_verify/carry.py).
A record that is smaller than those of fewer pieces takes their place, without its last pieces: nobody has to send it again,
and nothing has to be checked again.
A name that the records already have is not published on the word of the depositor: the site
owner asks who it is, and adds the name to confirmed_names.
The certificate goes to data/certificates; one that the record no longer uses is deleted.
Its signature is checked first, as it was with the deposit and will be after each push:
    pip install --require-hashes -r requirements-certificates.txt
The credit and the note that a deposited certificate may hold are not published.

The new record file is checked as a whole before it is written. Exit status: 0 when the
deposit is in the record, 1 when it brings nothing, 3 when a person must look, 4 when it
could not be checked now. For a list, 0, and the time of each step on the error output.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import sys
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify import certificates, free, obvious, rows, store  # noqa: E402
from packing_verify.carry import Contradiction, carry, case_of, key_of, load, n_max, name_of  # noqa: E402
from packing_verify.deposits import CONTRIBUTION_FORMAT, check_contribution, outcome  # noqa: E402
from packing_verify.names import Credited  # noqa: E402
from packing_verify.numbers import parse  # noqa: E402
from packing_verify.records import (CREDIT_SLOTS, MAX_FILE_BYTES, RECORD_FORMAT, ROUNDED_CERTIFICATE_GAP, _tree, area_side, beats_area, certificate_side,  # noqa: E402
                                    check_record, check_submission, compare_values, dumps, fills, is_exact, is_name, known_digits, link_host,
                                    proved_value, record_path, side_against)
from packing_verify.shapes import FREE  # noqa: E402

BEGUN = time.monotonic()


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


def check_name(deposit, credited, own=()):
    """Would this deposit be credited to the name of somebody else? own: names of its depositor, but not of who has a proof."""
    proof = is_proof(deposit)
    name = certificates.author(certificates.read(deposit["payload"]["certificate"])) if proof else public_name(deposit)
    if name in deposit.get("confirmed_names", []) or not proof and name in own:
        return
    if credited.has(name) and not (proof and credited.has_account(name)):
        raise taken(name, "withdraw it." if proof else "change the name of your account: this submission is then published under the new one.")


def deposit_source(deposit):
    return {"name": "Packing Arena", "id": "deposit-%d" % deposit["id"], "license": "CC BY 4.0"}


def certificate_of(deposit):
    return {k: v for k, v in deposit["payload"]["certificate"].items() if k not in ("credit", "note")}


def credit_to(deposit, name, **more):
    """A credit, with "ai" when the depositor says that an AI helped them."""
    return {"name": name, **more, **({"ai": True} if deposit.get("ai") else {})}


def best_entry(deposit, name):
    """The packing as the best entry of its case."""
    certificate = certificate_of(deposit)
    value = proved_value(certificate)
    return {"value": value, "found": credit_to(deposit, name, date=deposit["created_at"][:10]),
            **({"fills": True} if fills(deposit["payload"]["case"], value) else {}),
            "sources": [deposit_source(deposit)], "certificate": certificate}


def first_record(deposit, credits):
    """credits: those of the case, which may have a lower bound without a packing."""
    name = public_name(deposit)
    best = best_entry(deposit, name)
    record = {"format": RECORD_FORMAT, "case": deposit["payload"]["case"], "best": best, "credits": credits}
    return record, "first record %s by %s" % (best["value"], name)


def merge_packing(record, deposit):
    case, best, credits = record["case"], record["best"], record["credits"]
    try:
        result = outcome(deposit["payload"], record, checked=True)
    except ValueError as e:
        raise Refused(str(e)) from None
    except ArithmeticError as e:  # the side cannot be told from the value
        raise Unclear(str(e)) from None
    name = public_name(deposit)
    credit = credit_to(deposit, name, sources=[deposit_source(deposit)])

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
        if "from" in best.get("proved", {}):
            raise Refused("no proof is needed: it follows from the one about %s; a shorter one goes there" % name_of(best["proved"]["from"]))
        if "proved" in best:
            return merge_better_proof(record, credit)
        return dict(record, best=dict(best, proved=credit), credits=dict(credits, lower_bound=None)), "proof that %s is optimal by %s" % (payload["value"], name)
    bound, on_file = payload["bound"], credits["lower_bound"]
    what = "lower bound %s by %s" % (bound, name)
    if "proved" in best:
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


def credited_with(record, deposit):
    """The names that this record gives to the one who sent this packing: none when it is not there, None for a trivial one."""
    best = record.get("best", {})
    credit = best.get("certificate", {}).get("credit") or {}
    return [who.get("name") for who, sources in ((best.get("found") or {}, best.get("sources", [])), (credit, credit.get("sources", [])))
            if any(s.get("id") == deposit_source(deposit)["id"] for s in sources)]


def already_there(record, deposit):
    """Was this deposit published before? (The job that publishes may have stopped halfway.)"""
    if record is None:
        return False
    payload = deposit["payload"]
    if not is_proof(deposit):
        return bool(credited_with(record, deposit))
    # One file may prove several statements, and another account may have a copy of it.
    claim = certificates.read(payload["certificate"])
    return any((c["lean"]["sha256"], kind, value, c["name"]) == (claim["proof"]["sha256"], claim["kind"], claim["value"], certificates.author(claim))
               for _where, c, kind, value in certificates.lean_credits(record))


def errors_of(payload):
    """What is wrong with a deposited packing. This is the long part: the pieces are not looked at again after it."""
    return check_submission(payload)[0].errors


def merge(record, deposit, errors=None):
    """The new record and one line saying what changed. record: None when the case has none yet. errors: those of the packing, if they are known."""
    proof = is_proof(deposit)
    if proof and "certificate" not in deposit["payload"]:
        raise Refused("a proof is written in Lean, and sent with its certificate")
    if already_there(record, deposit):
        return record, "already there"
    if proof and record is None:
        raise Refused("there is no record for this case")
    if not proof and (errors := errors_of(deposit["payload"]) if errors is None else errors):
        raise Refused("invalid submission: " + "; ".join(errors))
    if proof:
        new, what = merge_contribution(record, deposit)
    elif record is None or "best" not in record:
        new, what = first_record(deposit, record["credits"] if record else dict.fromkeys(CREDIT_SLOTS))
    else:
        new, what = merge_packing(record, deposit)
    rep = check_record(new, fits=not proof)
    if not rep.ok:
        raise Unclear("; ".join(rep.errors))
    return new, what


class Batch:
    """Deposits added one after the other to the records of a folder, which are read once. Only write() changes the files."""

    def __init__(self, data):
        self.data, self.credited = data, Credited(None)
        self.records = load(data, self.credited.add)  # those that change are whole, as in self.files
        self.files, self.certificates = {}, {}  # the records and the certificates to write, by path and by name: None for a file to delete
        self.late = set()  # cases that have changed since the last look at what the proofs say of the other ones
        self.held, self.names = [], defaultdict(set)  # cases to try again, names of each user

    def record(self, path, case):
        """The whole record of a case, or its packing in rows or from another container, or None. self.records may be without its coordinates."""
        key = key_of(case)
        own = store.filled_in(path, self.records[key]) if key in self.records else rows.in_rows(path, case)
        return free.smallest(own, case, lambda other: self.record(record_path(self.data, other), other))

    def add(self, deposit, errors=None):
        """(exit status, what is said of this deposit). errors: see merge."""
        case = deposit["payload"]["case"]
        path = record_path(self.data, case)
        if path and self.late and (is_proof(deposit) or key_of(case) in self.late):
            self.carry()  # what it refuses is not this deposit
        try:
            if path is None:
                raise Refused("the site does not cover this case")
            if case in self.held:
                raise certificates.Unavailable("an earlier deposit about this case waits")
            return 0, self._add(deposit, case, path, errors)
        except (Refused, certificates.Invalid, certificates.Unavailable) as e:
            if isinstance(e, certificates.Unavailable):
                self.held.append(case)
            return 3 if isinstance(e, Unclear) else 4 if isinstance(e, certificates.Unavailable) else 1, "nothing changed: %s" % e

    def _add(self, deposit, case, path, errors):
        key, proof = key_of(case), is_proof(deposit)
        record = self.record(path, case)
        new, what = merge(record, deposit, errors)
        if proof:
            certificates.check_signature(deposit["payload"]["certificate"])
        text = self._text(new)
        if new is not record:
            check_name(deposit, self.credited, self.names[deposit.get("user")])
            if not proof:
                self.names[deposit.get("user")].add(public_name(deposit))
            self.credited.add(text)
        elif not proof:  # published by a run that stopped before it could say so: this name is theirs, for the next ones too
            self.names[deposit.get("user")].update(credited_with(record, deposit))
        self.records[key] = self.files[path] = new
        self.late.add(key)
        if not proof and new is not record:
            self.cut(new)
        if proof:
            self._keep(deposit["payload"]["certificate"], new is not record)
        before, after = ({certificates.file_name(case, kind, credit["lean"]["sha256"]) for _where, credit, kind, _value in certificates.lean_credits(r)}
                         if r else set() for r in (record, new))
        self.certificates.update(dict.fromkeys(before - after))
        return "%s: %s" % (path.relative_to(self.data).as_posix(), what)

    def cut(self, record):
        """Give the packing of this record, without its last pieces, to the cases just before that have a larger one. How many?"""
        case, best = record["case"], record["best"]
        if "certificate" not in best:
            return 0
        for n in range(case["n"] - 1, 0, -1):
            smaller = dict(case, n=n)
            path, key = record_path(self.data, smaller), key_of(smaller)
            old = self.record(path, smaller) if case["container"] in FREE else self.records.get(key) or rows.in_rows(path, smaller)
            if not old or "best" not in old or not obvious.gives_way(old["best"], best):
                return case["n"] - 1 - n
            self.records[key] = self.files[path] = dict(old, best=obvious.fewer(best, n))  # not in late: a series of deposits would have carry() at each one
        return case["n"] - 1

    def _keep(self, signed, new):
        claim = certificates.read(signed)
        name = certificates.file_name(claim["case"], claim["kind"], claim["proof"]["sha256"])
        kept = self.certificates[name] is not None if name in self.certificates else (self.data / "certificates" / name).exists()
        if new or not kept:  # sent again, it may name another run than the record
            self.certificates[name] = dumps(signed)

    def _text(self, record):
        text = dumps(record)
        size = len(text.encode("utf-8"))
        if size > MAX_FILE_BYTES:
            raise Refused("the record file would have %d bytes, more than %d" % (size, MAX_FILE_BYTES))
        return text

    def carry(self):
        """The other records of which the proofs say something else now. Returns their names."""
        try:
            changed = carry(self.records, n_max(self.data), rows.of(self.data))
        except Contradiction as e:
            raise Unclear("%s: one of the two is wrong" % e) from None
        for key, record in changed.items():
            path = record_path(self.data, case_of(key))
            record = store.filled_in(path, record)
            if record is None:
                del self.records[key]
            else:
                rep = check_record(record)
                if not rep.ok:
                    raise Unclear("; ".join(rep.errors))
                self.records[key] = record
            self.files[path] = record
        others = sorted("%s/%d" % (record_path(self.data, case_of(k)).parent.name, k[2]) for k in changed.keys() - self.late)
        self.late.clear()
        return others

    def state(self):
        """What add() and carry() change. The records themselves never change: another one takes their place."""
        c = self.credited
        return (dict(self.records), dict(self.files), dict(self.certificates), set(self.late), list(self.held),
                {user: set(names) for user, names in self.names.items()}, [set(s) for s in (c.whole, c.words, c.accounts, c.seen)])

    def back(self, state):
        c = self.credited
        self.records, self.files, self.certificates, self.late, self.held, names, (c.whole, c.words, c.accounts, c.seen) = state
        self.names = defaultdict(set, names)

    def add_all(self, deposits, errors):
        """What add() says of each one. When they do not hold together, each half goes alone, down to the deposit that is the cause."""
        before = self.state()
        try:
            said = [self.add(d, e) for d, e in zip(deposits, errors)]
            if self.late:
                self.carry()
            return said
        except Refused as e:
            step("%d together: %s" % (len(deposits), e))
            self.back(before)
            if len(deposits) == 1:
                return [(3 if isinstance(e, Unclear) else 1, "nothing changed: %s" % e)]
        half = len(deposits) // 2
        return self.add_all(deposits[:half], errors[:half]) + self.add_all(deposits[half:], errors[half:])

    def write(self):
        store.write(self.files)
        for name, text in self.certificates.items():
            path = self.data / "certificates" / name
            if text is None:
                path.unlink(missing_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8", newline="\n")


def known(deposits, seconds=None):
    """These deposits, and the errors of each one if there are enough packings to share between the processors: without
    the first one that is not checked after so many seconds, nor those that come after it."""
    packings = [i for i, d in enumerate(deposits) if not is_proof(d)]
    errors, end = [None] * len(deposits), seconds and time.monotonic() + seconds
    if len(packings) > 20:
        with multiprocessing.Pool() as pool:
            answers = pool.imap(errors_of, (deposits[i]["payload"] for i in packings))
            for i in packings:
                try:
                    errors[i] = answers.next(end and max(0, end - time.monotonic()))
                except multiprocessing.TimeoutError:
                    return deposits[:i], errors[:i]
    return deposits, errors


def step(what):
    """For the one who has to know where the time went."""
    print("%d s: %s" % (time.monotonic() - BEGUN, what), file=sys.stderr, flush=True)


def main(argv=None):
    ap = argparse.ArgumentParser(description="Turn valid deposits into changes of their record files.")
    ap.add_argument("deposit", type=Path)
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    ap.add_argument("--seconds", type=float)
    args = ap.parse_args(argv)
    deposit = json.loads(args.deposit.read_text(encoding="utf-8"))
    batch = Batch(args.data)
    if isinstance(deposit, list):
        step("%d records read" % len(batch.records))
        now, errors = known(deposit, args.seconds)
        step("%d deposits checked, of %d" % (len(now), len(deposit)))
        said = batch.add_all(now, errors) if now else []
        step("added, %d records to write" % len(batch.files))
        batch.write()
        step("written")
        print(json.dumps(said + [(4, "nothing changed: no time was left")] * (len(deposit) - len(now))))
        return 0
    status, what = batch.add(deposit)
    try:
        others = batch.carry() if batch.late else []
    except Refused as e:
        print("nothing changed: %s" % e)
        return 3 if isinstance(e, Unclear) else 1
    batch.write()
    print(what + ("; also changes %d other record(s), such as %s" % (len(others), others[0]) if others else ""))
    return status


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")  # a name may not fit the encoding of the console
    sys.exit(main())
