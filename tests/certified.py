"""Certificates for the tests, as GitHub writes them but for their signature."""

import base64
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from packing_verify import certificates, lean  # noqa: E402

FAMILIES = lean.families()
PROOF = b"theorem x : True := trivial\n"
SOURCE = {"repository": "ada/proofs", "commit": "0123456789abcdef0123456789abcdef01234567", "path": "Squares/Five.lean"}


def claim_of(family="squinsqu", n=5, kind="optimal", value=None, proof=PROOF, owner="ada"):
    return certificates.make_claim(FAMILIES[family], n, kind, value or lean.record_value(family, n), proof, dict(SOURCE, repository=owner + "/proofs"),
                                   "leanprover/lean4:v4.37.1", "checked by Lean", "2026-12-22")


def bundle_of(claim, **changes):
    statement = {"_type": "https://in-toto.io/Statement/v1", "predicateType": certificates.CLAIM_TYPE, "predicate": claim,
                 "subject": [{"name": claim["proof"]["path"], "digest": {"sha256": claim["proof"]["sha256"]}}], **changes}
    payload = base64.b64encode(json.dumps(statement).encode()).decode()
    return {"mediaType": "application/vnd.dev.sigstore.bundle.v0.3+json", "verificationMaterial": {},
            "dsseEnvelope": {"payload": payload, "payloadType": "application/vnd.in-toto+json", "signatures": [{"sig": "AAAA"}]}}


def contribution(claim, **changes):
    optimal = claim["kind"] == "optimal"
    return {"format": "packing-arena-contribution-1", "case": claim["case"], "kind": "optimality" if optimal else "lower_bound",
            "value" if optimal else "bound": claim["value"], "certificate": bundle_of(claim), **changes}
