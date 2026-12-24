"""Write the obvious packings (packing_verify/tilings.py) of the records that they improve, or that have
no packing, then give the other records what they say of them, until nothing changes.

    python tools/obvious_packings.py [--data data] [family ...]

This is for a new family in families.json, once its cases have a record, or a larger n_max. All the families
take about a minute.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import carry_proofs  # noqa: E402
from packing_verify.records import write  # noqa: E402
from packing_verify.tilings import better  # noqa: E402


def _better(family):
    return list(better(*family))


def main(argv=None):
    ap = argparse.ArgumentParser(description="Write the obvious packings that improve a record.")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    ap.add_argument("family", nargs="*", help="all of them by default")
    args = ap.parse_args(argv)
    families = json.loads((args.data / "families.json").read_text(encoding="utf-8"))["families"]
    families = [(args.data / "records" / f["id"], f["piece"], f["container"]) for f in families if not args.family or f["id"] in args.family]
    while True:  # what the records say of each other makes new ones, that may have an obvious packing too
        with ProcessPoolExecutor(min(len(families) or 1, max(1, (os.cpu_count() or 2) - 1))) as pool:
            new = [one for some in pool.map(_better, families) for one in some]
        for path, record in new:
            write(path, record)
            print(path.relative_to(args.data).as_posix(), record["best"]["value"])
        status = carry_proofs.main(["--data", str(args.data)])
        if status or not new:
            return status


if __name__ == "__main__":
    sys.exit(main())
