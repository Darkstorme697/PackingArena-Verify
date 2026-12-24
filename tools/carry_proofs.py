"""Give the records what the proofs about the parts of their pieces say (packing_verify/carry.py).

    python tools/carry_proofs.py [--data data]

tools/add_deposit.py does it for each deposit. This is for a change of the records by hand.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify.carry import carry, reader  # noqa: E402
from packing_verify.records import cut_cases, dumps  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser(description="Give the records what the proofs about the parts of their pieces say.")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    data = ap.parse_args(argv).data
    read = reader(data)
    for path in sorted(data.glob("records/*/*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        new = carry(record, read) if cut_cases(record["case"]) else record
        if new is not record:
            path.write_bytes(dumps(new).encode("utf-8"))
            print(path.relative_to(data).as_posix())
    return 0


if __name__ == "__main__":
    sys.exit(main())
