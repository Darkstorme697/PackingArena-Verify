"""Give the records what the proofs about other cases say of them (packing_verify/carry.py).

    python tools/carry_proofs.py [--data data]

tools/add_deposit.py does it for each deposit. This is for a change of the records by hand.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify.carry import carry, load  # noqa: E402
from packing_verify.records import dumps, record_path  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser(description="Give the records what the proofs about other cases say of them.")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    data = ap.parse_args(argv).data
    for record in carry(load(data)).values():
        path = record_path(data, record["case"])
        path.write_bytes(dumps(record).encode("utf-8"))
        print(path.relative_to(data).as_posix())
    return 0


if __name__ == "__main__":
    sys.exit(main())
