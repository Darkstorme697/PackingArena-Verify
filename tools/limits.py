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

from packing_verify.carry import load  # noqa: E402
from packing_verify.deposits import useless_from  # noqa: E402
from packing_verify.free import HOLDS, entry  # noqa: E402
from packing_verify.names import names_in  # noqa: E402


def limits(data):
    # Not for the packings in rows, by tens of thousands: the check of a deposit sees them.
    families, names = defaultdict(dict), set()
    for record in load(data, lambda text: names.update(names_in(text))).values():
        case = record["case"]
        if "best" not in record:  # a lower bound alone
            continue
        # Its packing is one of a free container too.
        free_ones = [(free, best) for free, held in HOLDS.items() if case["container"] in held and (best := entry(record["best"], case))]
        for container, best in ((case["container"], record["best"]), *free_ones):
            # A little more: the database computes with some 16 digits, and must refuse nothing by mistake.
            limit, cases = int(useless_from({"best": best}) * 10 ** 12) + 2, families[case["piece"], container]
            if case["n"] not in cases or limit < cases[case["n"]][0]:
                cases[case["n"]] = [limit, best["value"], "fills" in best]
    for cases in families.values():
        for known in cases.values():
            known[0] = "%d.%012d" % divmod(known[0], 10 ** 12)
    return {"limits": [[*family, cases] for family, cases in families.items()], "names": sorted(names)}


if __name__ == "__main__":
    print(json.dumps(limits(ROOT / "data")))
