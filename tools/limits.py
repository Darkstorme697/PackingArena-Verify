"""What the database of the site refuses at once, from the records: python tools/limits.py

Prints {"limits": [[piece, container, {n: [side, value, filled], ...}], ...], "names": [...]}: the side from which a packing
brings nothing, for each case of each family, and the names that are credited already.
"""

import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify.deposits import useless_from  # noqa: E402
from packing_verify.names import credited_names  # noqa: E402


def limits(data):
    # Not for the packings in rows, by tens of thousands: the check of a deposit sees them.
    families = defaultdict(dict)
    for path in data.glob("records/*/*.json"):
        record = json.loads(path.read_text(encoding="utf-8"))
        case = record["case"]
        if "best" not in record:  # a lower bound alone
            continue
        # A little more: the database computes with some 16 digits, and must refuse nothing by mistake.
        limit = int(useless_from(record) * 10 ** 12) + 2
        families[case["piece"], case["container"]][case["n"]] = ["%d.%012d" % divmod(limit, 10 ** 12), record["best"]["value"], "fills" in record["best"]]
    return [[*family, cases] for family, cases in families.items()]


if __name__ == "__main__":
    print(json.dumps({"limits": limits(ROOT / "data"), "names": credited_names(ROOT / "data")}))
