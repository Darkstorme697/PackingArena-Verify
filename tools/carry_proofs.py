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

from packing_verify import store  # noqa: E402
from packing_verify.carry import carry, case_of, load, n_max  # noqa: E402
from packing_verify.records import record_path  # noqa: E402
from packing_verify.rows import completed  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser(description="Give the records what the proofs about other cases say of them.")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    data = ap.parse_args(argv).data
    new = {}
    for key, record in carry(load(data), n_max(data)).items():
        path = record_path(data, case_of(key))
        new[path] = store.filled_in(path, completed(data, record))
    store.write(new)
    for path in new:
        print(path.relative_to(data).as_posix())
    return 0


if __name__ == "__main__":
    sys.exit(main())
