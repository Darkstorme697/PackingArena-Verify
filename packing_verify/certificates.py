"""A certificate: the verdict on a Lean proof, signed by GitHub.

The proof is judged (tools/judge_lean.py) by .github/workflows/certify.yml of this
repository, which anyone can run from their own public repository. What was judged is
then signed for that workflow file by Sigstore (https://www.sigstore.dev), from an
identity that GitHub gives to a run and that nobody can choose. So a certificate is
checked in a second, without running Lean again, whoever sends it.

Reading a certificate needs the standard library only. Its signature is checked by the
library of Sigstore (tools/check_certificates.py).
"""

from __future__ import annotations

import base64
import functools
import hashlib
import http.client
import json
import os
import re
import urllib.error
import urllib.request
from pathlib import Path

from . import lean
from .records import DATE, check_case, check_keys

BUNDLE_TYPE = "application/vnd.dev.sigstore.bundle"
CLAIM_TYPE = "https://github.com/Darkstorme697/PackingArena-Verify/lean-proof/v1"
# The branch is a part of the identity, and must be compared whole: GitHub runs a workflow
# of this repository at any commit, even one that only a fork has, where the file may say
# anything. Such a signature ends with that commit, or with another branch.
# A signature also tells the commit of this file (policy.OIDCBuildSignerDigest). Should a version
# of it prove wrong, refuse its commits in check_signature: GitHub lets anyone run it again.
WORKFLOW = "https://github.com/Darkstorme697/PackingArena-Verify/.github/workflows/certify.yml@refs/heads/main"
ISSUER = "https://token.actions.githubusercontent.com"
OWNER_NUMBER = "1.3.6.1.4.1.57264.1.17"  # in a signature: the owner of the repository that ran the workflow
MAX_CERTIFICATE_BYTES = 150_000

LEAN_KIND = {"optimality": "optimal", "lower_bound": "lower_bound"}  # words of a deposit -> of a statement
REPOSITORY = re.compile(r"[A-Za-z0-9-]{1,39}/[A-Za-z0-9._-]{1,100}")
COMMIT = re.compile(r"[0-9a-f]{40}")
SHA256 = re.compile(r"[0-9a-f]{64}")
PATH = re.compile(r"(?!.*(?:^|/)\.{1,2}/)(?:[A-Za-z0-9._-]+/)*[A-Za-z0-9._-]+\.lean")
MAX_PATH = 200


class Invalid(Exception):
    """The certificate is not one, or not from us."""


class Unavailable(Exception):
    """The fault is on our side: nothing is said about the certificate."""


def statement_hash(family, n, kind, value):
    return hashlib.sha256(lean.challenge(family, n, kind, value).encode("utf-8")).hexdigest()


def make_claim(family, n, kind, value, proof, source, toolchain, verdict, date):
    """What certify.yml has signed. source: the repository, the commit and the path of the proof.
    The size leaves the comments out (lean.size)."""
    return {
        "case": {"piece": family["piece"], "container": family["container"], "n": n},
        "kind": kind,
        "value": value,
        "statement": statement_hash(family, n, kind, value),
        "proof": dict(source, sha256=hashlib.sha256(proof).hexdigest(), bytes=lean.size(proof.decode("utf-8"))),
        "lean": toolchain,
        "verdict": verdict,
        "date": date,
    }


def proof_url(claim):
    proof = claim["proof"]
    return "https://github.com/%s/blob/%s/%s" % (proof["repository"], proof["commit"], proof["path"])


def _matches(pattern, text, longest=300):
    return isinstance(text, str) and len(text) <= longest and pattern.fullmatch(text) is not None


def _well_formed(claim):
    proof = claim.get("proof")
    rep = _Quiet()
    return (check_case(rep, claim.get("case")) and claim.get("kind") in LEAN_KIND.values() and isinstance(claim.get("value"), str)
            and isinstance(proof, dict) and _matches(REPOSITORY, proof.get("repository")) and _matches(COMMIT, proof.get("commit"))
            and _matches(PATH, proof.get("path"), MAX_PATH) and _matches(SHA256, proof.get("sha256"))
            and type(proof.get("bytes")) is int and proof["bytes"] > 0
            and _matches(SHA256, claim.get("statement")) and _matches(DATE, claim.get("date")))


class _Quiet:
    def error(self, where, message):
        pass


def read(bundle):
    """What a certificate says. Its signature is not checked here."""
    try:
        if not bundle["mediaType"].startswith(BUNDLE_TYPE) or len(json.dumps(bundle)) > MAX_CERTIFICATE_BYTES:
            raise ValueError
        statement = json.loads(base64.b64decode(bundle["dsseEnvelope"]["payload"], validate=True))
        kind, claim, subject = statement["predicateType"], statement["predicate"], statement["subject"]
    except (AttributeError, KeyError, TypeError, ValueError, RecursionError):
        raise Invalid("this is not a certificate") from None
    if kind != CLAIM_TYPE or not isinstance(claim, dict) or not _well_formed(claim):
        raise Invalid("this certificate is not about a Lean proof of Packing Arena")
    if subject != [{"name": claim["proof"]["path"], "digest": {"sha256": claim["proof"]["sha256"]}}]:
        raise Invalid("the certificate names two different proofs")
    return claim


@functools.lru_cache(maxsize=None)
def _verifier():
    """With the keys of Sigstore, downloaded once."""
    from sigstore.verify import Verifier
    return Verifier.production()


@functools.lru_cache(maxsize=None)
def _owner_type(number):
    """What GitHub says of an account: "User" or "Organization". None when there is no such account.
    60 questions an hour, or more with a token in GH_TOKEN."""
    request = urllib.request.Request("https://api.github.com/user/" + number)
    if os.environ.get("GH_TOKEN"):
        request.add_unredirected_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    try:
        with urllib.request.urlopen(request, timeout=20) as answer:
            return json.loads(answer.read())["type"]
    except (OSError, ValueError, KeyError, TypeError, http.client.HTTPException) as e:
        if isinstance(e, urllib.error.HTTPError) and e.code == 404:
            return None
        raise Unavailable("GitHub did not say who owns the repository of the proof: %s: %s" % (type(e).__name__, e)) from e


def _owner_number(certificate):
    """certificate: that of the signature, once it is checked."""
    for extension in certificate.extensions:
        if extension.oid.dotted_string == OWNER_NUMBER:
            text = extension.value.value  # in DER: 12 for a text, its length, the text
            if re.fullmatch(rb"\x0c[\x01-\x14][0-9]+", text) and text[1] == len(text) - 2:
                return text[2:].decode()
    raise Invalid("the signature does not say who owns the repository of the proof")


def check_signature(bundle, workflow=WORKFLOW, owner=True):
    """Was this signed in a run of our workflow, on a machine of GitHub, for a public repository of a person?

    An organization can replace the machines of GitHub by its own. certify.yml refuses them, but what it
    reads is as old as the event, which a run started again keeps: so GitHub is asked again here.
    owner=False leaves that question out, for certificates that were accepted before.
    """
    try:
        from sigstore.errors import Error
        from sigstore.models import Bundle, InvalidBundle
        from sigstore.verify import policy
        verifier = _verifier()
    except Exception as e:  # the library is missing, or the keys of Sigstore could not be downloaded
        raise Unavailable("the signature could not be checked: %s: %s" % (type(e).__name__, e)) from e
    try:
        signed = Bundle.from_json(json.dumps(bundle))
        verifier.verify_dsse(signed, policy.AllOf([
            policy.Identity(identity=workflow, issuer=ISSUER),
            policy.OIDCRunnerEnvironment("github-hosted"),
            policy.OIDCSourceRepositoryVisibility("public"),
        ]))
    except (Error, InvalidBundle, ValueError) as e:
        raise Invalid("not signed by the check of Packing Arena: %s" % " ".join(str(e).split())[:200]) from None
    if owner:
        kind = _owner_type(_owner_number(signed.signing_certificate))
        if kind != "User":
            raise Invalid("the repository of the proof must belong to a personal account of GitHub, not to %s"
                          % ("an account that is gone" if kind is None else "an organization" if kind == "Organization" else kind))


def check_deposit(rep, doc):
    """Is the certificate of a contribution about this very contribution? Not its signature."""
    try:
        claim = read(doc["certificate"])
    except Invalid as e:
        rep.error("certificate", str(e))
        return
    value = doc.get("value" if doc["kind"] == "optimality" else "bound")
    for what, said, sent in (("case", claim["case"], doc["case"]), ("kind", claim["kind"], LEAN_KIND[doc["kind"]]),
                             ("value", claim["value"], value)):
        if said != sent:
            rep.error("certificate", "the certificate is about another %s" % what)
            return
    _check_statement(rep, "certificate", claim)
    if rep.ok:
        rep.notes.append("Lean proof of %d bytes, certified on %s" % (claim["proof"]["bytes"], claim["date"]))


def _family(case):
    return next((f for f in lean.families().values() if (f["piece"], f["container"]) == (case["piece"], case["container"])), None)


def _check_statement(rep, where, claim):
    case, family = claim["case"], _family(claim["case"])
    try:
        same = family is not None and statement_hash(family, case["n"], claim["kind"], claim["value"]) == claim["statement"]
    except (ValueError, ArithmeticError):
        same = False
    if not same:
        rep.error(where, "the statement of this case has changed since: the proof must be certified again")


def author(claim):
    """Who is credited for a proof: the account of GitHub that has it, the only name that the signature proves."""
    return claim["proof"]["repository"].split("/")[0]


def credit_of(claim):
    """What a record keeps of a certificate; the rest is in the file of data/certificates."""
    return {"sha256": claim["proof"]["sha256"], "bytes": claim["proof"]["bytes"]}


def file_name(case, kind, sha256):
    """One file may prove several statements: its hash is not enough."""
    family = _family(case)
    return "%s-%d-%s-%s.json" % (family["id"] if family else "unknown", case["n"], kind, sha256)


def lean_credits(record):
    """(where, credit, kind, value) of the credits of a record that rest on a certificate."""
    best, credits = record.get("best", {}), record.get("credits") or {}
    slots = [("best proved", best.get("proved"), "optimal", best.get("value"))]
    slots += [("credits " + slot, credits.get(slot), "optimal", best.get("value")) for slot in ("first_lean_proof", "best_proof")]
    bound = credits.get("lower_bound")
    slots.append(("credits lower_bound", bound, "lower_bound", bound and bound["value"]))
    return [s for s in slots if s[1] and "lean" in s[1]]


def check_record_certificates(rep, record, folder):
    """Does each Lean proof of a record have its certificate, about the same thing?"""
    for where, credit, kind, value in lean_credits(record):
        path = Path(folder, file_name(record["case"], kind, credit["lean"]["sha256"]))
        try:
            claim = read(json.loads(path.read_text(encoding="utf-8")))
        except OSError:
            rep.error(where, "there is no certificate %s" % path.name)
            continue
        except (Invalid, ValueError, RecursionError) as e:
            rep.error(where, "certificate %s: %s" % (path.name, e))
            continue
        if (claim["case"], claim["kind"], claim["value"], credit_of(claim)) != (record["case"], kind, value, credit["lean"]):
            rep.error(where, "the certificate %s is about something else" % path.name)
        elif proof_url(claim) not in [s.get("url") for s in credit.get("sources", [])]:
            rep.error(where, "the sources do not have the link to the proof")
        _check_statement(rep, where, claim)
