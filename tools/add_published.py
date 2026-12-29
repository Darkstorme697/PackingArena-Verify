"""Add to the records the packings that another site publishes: values, credits, and coordinates when it gives them.

    python tools/add_published.py sources/packomania/*/2026-12-26.tsv [--coordinates FILE] [--data data]

A line of the table: family, n, value ("5.75282433+"), found by, date, paper, link of the paper, page, between tabs.
Without a value, it is the one of the coordinates. FILE is {"cirincir/25": certificate, ...}.

It follows the rule of the credits, whatever was sent to Packing Arena in the meantime:
  * a case without a packing gets this one;
  * a larger record gives way to it: a lower bound on file stays;
  * the same value on file gets the credit of the table, which was the first to publish it. Its coordinates
    stay, with the name of who sent them;
  * a smaller record does not change.
A table that has been put right may be added again: only what differs changes.
Every record is checked before anything is written, and the proofs about other cases are carried (packing_verify/carry.py).
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))

from add_deposit import Batch  # noqa: E402
from packing_verify.carry import key_of  # noqa: E402
from packing_verify.numbers import enclose_expression, parse_published  # noqa: E402
from packing_verify.records import CREDIT_SLOTS, RECORD_FORMAT, check_published, check_record, fills, is_exact, is_truncated, proved_value, record_path  # noqa: E402

SITES = {"www.packomania.com": "Packomania", "minmaxarena.com": "MinMax Arena", "erich-friedman.github.io": "Erich's Packing Center",
         "squaremath.org": "The Squares Project"}
# The work of one person or team, on a site that hosts others.
WORKS = {"https://zenodo.org/records/7574070": "Paolo Amore",
         "https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1a1": "Graham and Lubachevsky"}
LICENSES = {"MinMax Arena": "CC BY 4.0", "Paolo Amore": "CC BY 4.0", "The Squares Project": "CC BY 4.0"}
# Two sides closer than this are the same packing, tightened by two programs.
SAME = 1e-9
# An exact size, and the one of its coordinates (FORMAT.md, § 4).
ROUNDED = 1e-6
NOTE = "Coordinates of the source, tightened by Packing Arena."


def read_table(path):
    """(family, n, value or None, credit, page), for each line. No credit: the page does not say who found the packing."""
    for line in path.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            family, n, value, name, date, paper, link, page = line.split("\t")
            credit = {"name": name, **({"date": date} if date else {}), **({"sources": [{"name": paper, "url": link}]} if paper else {})} if name else None
            yield family, int(n), value or None, credit, page


def published_entry(case, value, credit, page, certificate, day):
    """The best entry of a case, as the other site gives it."""
    source = {"name": WORKS.get(page) or SITES[page.split("/")[2]], "url": page, "accessed": day}
    if source["name"] in LICENSES:
        source.update({} if page.endswith(".html") else {"id": page.rsplit("/", 1)[1]}, license=LICENSES[source["name"]])
    entry = {"value": value, **({"found": credit} if credit else {"unnamed": True}), "sources": [source]}
    if certificate:
        # A size that the site knows exactly stays so, with coordinates that are rounded.
        own = proved_value(certificate)
        if not (value and is_exact(value) and not is_exact(own) and compare(own, value, ROUNDED) == 0):
            entry["value"] = own
        sender = certificate.get("credit", {})
        entry.update(certificate=certificate, **({} if sender and "sources" not in sender else {"note": NOTE}))
        if value and is_truncated(value) and check_published(own, value):
            entry["published"] = value
        if sender.get("sources", [{}])[0].get("url") == page or credit and sender.get("name") == credit["name"]:
            entry["certificate"] = {k: v for k, v in certificate.items() if k != "credit"}  # found and sent by the same person
    if fills(case, entry["value"]):
        entry["fills"] = True
    return entry


def bounds(value):
    """The numbers between which it is."""
    low, high = parse_published(value) if is_truncated(value) else enclose_expression(value, 128)
    return float(low), float(high)


def compare(old, new, same=SAME):
    """-1 when the value on file is smaller, 0 when it is the same, 1 when it is larger."""
    (a, b), (c, d) = bounds(old), bounds(new)
    return -1 if b < c - same else 1 if a > d + same else 0


def with_credit(old, new):
    """The entry on file, credited to who published the packing first."""
    certificate = old.get("certificate")
    if certificate is None or is_exact(new["value"]) and not is_exact(old["value"]):
        return new
    entry = {k: v for k, v in old.items() if k != "published"} | {"found": new["found"], "sources": new["sources"]}
    if "credit" not in certificate and "found" in old and old["sources"] != new["sources"]:  # what was sent was the whole record
        sender = {k: v for k, v in old["found"].items() if k in ("name", "ai")}
        entry["certificate"] = {**certificate, "credit": {**sender, "sources": old["sources"]}}
    digits = new["value"] if is_truncated(new["value"]) else new.get("published")
    if digits and check_published(old["value"], digits):
        entry["published"] = digits
    return entry


def add(batch, family, n, new):
    """What happens to this case: "new", "better", "same", "smaller" or "there"."""
    case = {"piece": family["piece"], "container": family["container"], "n": n}
    path, key = record_path(batch.data, case), key_of(case)
    record = batch.record(path, case) or {"format": RECORD_FORMAT, "case": case, "credits": dict.fromkeys(CREDIT_SLOTS)}
    old, credits = record.get("best"), record["credits"]
    if old is None:
        best, what = new, "new"
    else:
        order = compare(old["value"], new["value"])
        if order < 0:
            return "smaller"
        if order == 0 and ("found" not in new or with_credit(old, new) == old):
            return "there"
        # An obvious packing, which nobody is credited for, gives way to a smaller one.
        if "proved" in old and order > 0 or old.get("trivial") and (order == 0 or "fills" in old):
            sys.exit("%s/%d: %s, but %s on file: a person must look" % (family["id"], n, new["value"], old["value"]))
        if order == 0:
            best, what = with_credit(old, new), "same"
        else:
            best, what = new, "better"
            credits = {slot: credits[slot] if slot == "lower_bound" else None for slot in credits}
    record = {**record, "best": best, "credits": credits}
    rep = check_record(record)
    if not rep.ok:
        sys.exit("%s/%d: %s" % (family["id"], n, "; ".join(rep.errors)))
    batch.records[key] = batch.files[path] = record
    batch.late.add(key)
    return what


def main(argv=None):
    ap = argparse.ArgumentParser(description="Add to the records the packings that another site publishes.")
    ap.add_argument("tables", type=Path, nargs="+")
    ap.add_argument("--coordinates", type=Path)
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    args = ap.parse_args(argv)
    families = {f["id"]: f for f in json.loads((args.data / "families.json").read_text(encoding="utf-8"))["families"]}
    certificates = json.loads(args.coordinates.read_text(encoding="utf-8")) if args.coordinates else {}
    batch, said, before = Batch(args.data), Counter(), []
    for day, (family, n, value, credit, page) in ((table.stem, line) for table in args.tables for line in read_table(table)):
        family = families[family]
        certificate = certificates.get("%s/%d" % (family["id"], n))
        if value is None and certificate is None:
            sys.exit("%s/%d: no value and no coordinates" % (family["id"], n))
        case = {"piece": family["piece"], "container": family["container"], "n": n}
        old = (batch.records.get(key_of(case)) or {}).get("best")
        what = add(batch, family, n, published_entry(case, value, credit, page, certificate, day))
        if what in ("new", "better"):
            batch.cut(batch.records[key_of(case)])
        said[what] += 1
        if old and what != "there":
            before.append("%s/%d: %s by %s, %s" % (family["id"], n, old["value"][:14], old.get("found", {}).get("name"), what))
    others = batch.carry()
    batch.write()
    print(*before, sep="\n")
    print(dict(said), "; also changes %d other record(s)" % len(others))
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    sys.exit(main())
