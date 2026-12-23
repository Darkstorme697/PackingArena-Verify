"""Check the signature of certificates of Lean proofs (packing_verify/certificates.py).

    pip install --require-hashes -r requirements-certificates.txt
    python tools/check_certificates.py [--owners] FILE_OR_FOLDER...

--owners also asks GitHub whether each repository belongs to a person. That is done when a
certificate is received (tools/add_deposit.py), and not again for all of them at each push:
GitHub answers 60 questions an hour, and a person may leave.
"""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from packing_verify import certificates  # noqa: E402


def main(argv=None):
    parser = argparse.ArgumentParser(description="Check the signature of certificates of Lean proofs.")
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--owners", action="store_true", help="also ask GitHub whether each repository belongs to a person")
    args = parser.parse_args(argv)
    files = [f for p in args.paths for f in (sorted(p.glob("*.json")) if p.is_dir() else [p] if p.is_file() else [])]
    bad = 0
    for path in files:
        try:
            bundle = json.loads(path.read_text(encoding="utf-8"))
            claim = certificates.read(bundle)
            certificates.check_signature(bundle, owner=args.owners)
        except (certificates.Invalid, ValueError, RecursionError) as e:
            bad += 1
            print("FAIL  %s: %s" % (path, e))
        else:
            case = claim["case"]
            print("ok    %s: %d %s in %s, %s %s, proof of %d bytes, %s" % (
                path, case["n"], case["piece"], case["container"], claim["kind"], claim["value"], claim["proof"]["bytes"],
                certificates.proof_url(claim)))
    print("%d certificate(s), %d invalid" % (len(files), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
