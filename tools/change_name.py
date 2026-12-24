"""Put the new name of a user of the site on the packings that they have published.

    python tools/change_name.py change.json [--data data]

change.json is written by the site, which runs this by itself:
{"name": "...", "confirmed_names": ["..."], "deposits": [{"id": 12, "case": {...}}, ...]}
with all the packings of that user that were published. The records say which deposit a packing,
or its coordinates, came from: nothing else changes, not even the same name on another record.
A record that a better packing has replaced since no longer names anybody for the first one.

As in tools/add_deposit.py, a name that the records already have, for something else, waits for
the site owner. Same exit status: 0 when the records have the new name, 1 when it cannot be
published, 3 when a person must look. Then no file is changed.
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(Path(__file__).resolve().parent)]

from add_deposit import Refused, Unclear, deposit_source, public_name, taken  # noqa: E402
from packing_verify.names import Credited  # noqa: E402
from packing_verify.records import check_record, dumps, record_path  # noqa: E402


def named(record, ids, name):
    """The record with this name on what came from these deposits."""
    record = copy.deepcopy(record)
    best = record.get("best", {})
    credit = best.get("certificate", {}).get("credit", {})
    for person, sources in ((best.get("found"), best.get("sources", [])), (credit, credit.get("sources", []))):
        if person and any(s.get("id") in ids for s in sources):
            person["name"] = name
    return record


def changes(change, data):
    """{path: new record}."""
    name = public_name({"display_name": change["name"]})
    ids = {deposit_source(d)["id"] for d in change["deposits"]}
    records = {}
    for deposit in change["deposits"]:
        path = record_path(data, deposit["case"])
        if path and path.is_file():
            records[path] = json.loads(path.read_text(encoding="utf-8"))
    # The names of this user do not count: "ada" may become "Ada".
    others = Credited(data, {path: dumps(named(record, ids, "")) for path, record in records.items()})
    if name not in change.get("confirmed_names", []) and others.has(name):
        raise taken(name, "change the name of your account again: until then, your published packings keep the old one.")
    new = {path: named(record, ids, name) for path, record in records.items()}
    for path, record in new.items():
        rep = check_record(record)
        if not rep.ok:
            raise Unclear("; ".join(rep.errors))
    return {path: record for path, record in new.items() if record != records[path]}


def main(argv=None):
    ap = argparse.ArgumentParser(description="Put the new name of a user on their published packings.")
    ap.add_argument("change", type=Path)
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    args = ap.parse_args(argv)
    try:
        new = changes(json.loads(args.change.read_text(encoding="utf-8")), args.data)
    except Refused as e:
        print("nothing changed: %s" % e)
        return 3 if isinstance(e, Unclear) else 1
    for path, record in new.items():
        path.write_bytes(dumps(record).encode("utf-8"))
    print("%d record(s) changed" % len(new))
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")  # a name may not fit the encoding of the console
    sys.exit(main())
