"""Put the name of a user of the site, and what they say of AI, on the packings that they have published.

    python tools/change_name.py change.json [--data data]

change.json is written by the site, which runs this by itself:
{"name": "...", "confirmed_names": ["..."], "deposits": [{"id": 12, "ai": true}, ...]}
with all the packings of that user that were published. "ai" is true for those that they found with
the help of an AI. The records say which deposit a packing,
or its coordinates, came from, also a packing of more pieces that serves for fewer: nothing else
changes, not even the same name on another record.
A record that a better packing has replaced since no longer names anybody for the first one.

As in tools/add_deposit.py, a name that the records already have, for something else, waits for
the site owner. Same exit status: 0 when the records have the new name, 1 when it cannot be
published, 3 when a person must look. Then no file is changed.
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(Path(__file__).resolve().parent)]

from add_deposit import Refused, Unclear, deposit_source, public_name, taken  # noqa: E402
from packing_verify.names import Credited  # noqa: E402
from packing_verify.records import dumps  # noqa: E402


def named(record, deposits, name):
    """The record with this name on what came from these deposits: {id of the source: found with an AI}."""
    record = copy.deepcopy(record)
    best = record.get("best", {})
    credit = best.get("certificate", {}).get("credit", {})
    found = best.get("found") or {}
    for person, sources in ((found, best.get("sources", []) + found.get("sources", [])), (credit, credit.get("sources", []))):
        for ai in [deposits[s["id"]] for s in sources if s.get("id") in deposits] if person else []:
            person["name"] = name
            person.pop("ai", None)
            if ai:
                person["ai"] = True
    return record


def changes(change, data):
    """{path: new record}."""
    name = public_name({"display_name": change["name"]})
    deposits = {deposit_source(d)["id"]: bool(d.get("ai")) for d in change["deposits"]}
    records = {}
    for path in Path(data, "records").glob("*/*.json"):
        text = path.read_text(encoding="utf-8")
        if not deposits.keys().isdisjoint(re.findall(r'"id": "(deposit-\d+)"', text)):
            records[path] = json.loads(text)
    # The names of this user do not count: "ada" may become "Ada".
    others = Credited(data, {path: dumps(named(record, deposits, "")) for path, record in records.items()})
    if name not in change.get("confirmed_names", []) and others.has(name):
        raise taken(name, "change the name of your account again: until then, your published packings keep the old one.")
    # The records are valid already, and a name takes no check of their packings, which is long.
    new = {path: named(record, deposits, name) for path, record in records.items()}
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
