"""Check the signature of certificates of Lean proofs (packing_verify/certificates.py).

    pip install --require-hashes -r requirements-certificates.txt
    python tools/check_certificates.py FILE_OR_FOLDER...
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from packing_verify import certificates  # noqa: E402


def main(argv=None):
    paths = [Path(p) for p in (sys.argv[1:] if argv is None else argv)]
    files = [f for p in paths for f in (sorted(p.glob("*.json")) if p.is_dir() else [p] if p.is_file() else [])]
    bad = 0
    for path in files:
        try:
            bundle = json.loads(path.read_text(encoding="utf-8"))
            claim = certificates.read(bundle)
            certificates.check_signature(bundle)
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
