"""Write the records of the cases whose pieces fill the container (packing_verify/fillings.py), then
give the other records what they say of them.

    python tools/fill_containers.py [--data data]

This is for a new family in families.json, or a larger n_max: nobody has to look for these cases.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import carry_proofs  # noqa: E402
from packing_verify.fillings import complete  # noqa: E402
from packing_verify.records import write  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser(description="Write the records of the cases whose pieces fill the container.")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    data = ap.parse_args(argv).data
    for path, record in complete(data):
        write(path, record)
        print(path.relative_to(data).as_posix())
    return carry_proofs.main(["--data", str(data)])


if __name__ == "__main__":
    sys.exit(main())
