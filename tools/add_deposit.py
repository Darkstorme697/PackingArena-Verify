"""Turn a reviewed deposit into a change of its record file.

    python tools/add_deposit.py deposit.json [--data data]

deposit.json is written by the review job of the site:
{"id": 12, "created_at": "2026-12-21T...", "display_name": "...", "payload": <submission file>}

  * better than the record: the deposit becomes the best entry, credited to
    display_name, and the previous best goes on top of the history;
  * same value, or within the published digits, and the record has no
    coordinates: they are added to it, with their own credit;
  * anything else changes nothing.

The new record file is checked as a whole before it is written.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify.records import check_record, check_submission, compare_values, dumps  # noqa: E402


class Refused(Exception):
    pass


def proved_value(certificate):
    """The value side / unit, as an expression."""
    side, unit = certificate["side"], certificate.get("unit", "1")
    if unit == "1":
        return side

    def factor(s):
        return s if s.replace(".", "", 1).isdigit() else "(%s)" % s

    return "%s/%s" % (factor(side), factor(unit))


def record_path(data, case):
    families = json.loads((data / "families.json").read_text(encoding="utf-8"))["families"]
    for f in families:
        if (f["piece"], f["container"]) == (case["piece"], case["container"]):
            path = data / "records" / f["id"] / ("%d.json" % case["n"])
            if path.is_file():
                return path
    raise Refused("no record file for this case")


def merge(record, deposit):
    """The new record and one line saying what changed."""
    payload = deposit["payload"]
    rep, _side = check_submission(payload, "deposit")
    if not rep.ok:
        raise Refused("invalid deposit: " + "; ".join(rep.errors))
    name = (deposit.get("display_name") or "").strip()
    if not name:
        raise Refused("the depositor has no public name")
    best = record["best"]
    certificate = {k: v for k, v in payload["certificate"].items() if k != "credit"}
    source = {"name": "Packing Arena", "id": "deposit-%d" % deposit["id"], "license": "CC BY 4.0"}
    value = proved_value(certificate)
    new = dict(record)
    if compare_values(value, best["value"]) == -1:
        if any((record.get("credits") or {}).values()):
            raise Refused("this record has filled credits: decide by hand which ones still hold")
        new["best"] = {"value": value, "status": "found", "holder": name, "date": deposit["created_at"][:10],
                       "sources": [source], "certificate": certificate}
        new["history"] = [best] + record.get("history", [])
        what = "new record %s by %s, was %s" % (value, name, best["value"])
    elif best.get("certificate") is None:
        new["best"] = dict(best, certificate=dict(certificate, credit={"name": name, "sources": [source]}))
        what = "coordinates by %s for the value %s" % (name, best["value"])
    else:
        raise Refused("not better than %s, which already has coordinates" % best["value"])
    rep = check_record(new, "record")
    if not rep.ok:
        raise Refused("; ".join(rep.errors))
    return new, what


def main(argv=None):
    ap = argparse.ArgumentParser(description="Turn a reviewed deposit into a change of its record file.")
    ap.add_argument("deposit", type=Path)
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    args = ap.parse_args(argv)
    deposit = json.loads(args.deposit.read_text(encoding="utf-8"))
    try:
        path = record_path(args.data, deposit["payload"]["case"])
        new, what = merge(json.loads(path.read_text(encoding="utf-8")), deposit)
    except Refused as e:
        print("nothing changed: %s" % e)
        return 1
    path.write_text(dumps(new), encoding="utf-8", newline="\n")
    print("%s: %s" % (path.relative_to(args.data).as_posix(), what))
    return 0


if __name__ == "__main__":
    sys.exit(main())
