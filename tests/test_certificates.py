import base64
import copy
import hashlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
import urllib.error
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "tests")]

import add_deposit  # noqa: E402
import certify  # noqa: E402
import check_certificates  # noqa: E402
from certified import PROOF, SOURCE, bundle_of, claim_of, contribution  # noqa: E402
from packing_verify import certificates, lean  # noqa: E402
from packing_verify.__main__ import check_file  # noqa: E402
from packing_verify.deposits import check_contribution  # noqa: E402
from packing_verify.records import dumps  # noqa: E402

try:
    import sigstore  # noqa: F401
except ImportError:
    sigstore = None

def record_of(family, n):
    return json.loads((ROOT / "data/records" / family / ("%d.json" % n)).read_text(encoding="utf-8"))


class Reading(unittest.TestCase):
    def test_a_certificate_says_what_was_proved(self):
        claim = claim_of()
        self.assertEqual(certificates.read(bundle_of(claim)), claim)
        self.assertEqual(claim["value"], record_of("squinsqu", 5)["best"]["value"])
        self.assertEqual(claim["proof"]["bytes"], len(PROOF) - 1)  # without the end of the line
        self.assertEqual(certificates.proof_url(claim), "https://github.com/ada/proofs/blob/%s/Squares/Five.lean" % SOURCE["commit"])

    def test_what_is_not_one(self):
        good = claim_of()
        other = json.loads((ROOT / "tests/attestations/uv.json").read_text(encoding="utf-8"))
        for bad in (None, 3, "x", [], {}, {"mediaType": 3}, {"mediaType": certificates.BUNDLE_TYPE},
                    dict(bundle_of(good), dsseEnvelope={"payload": "%%%"}), dict(bundle_of(good), dsseEnvelope={"payload": "e30="}),
                    dict(bundle_of(good), extra="x" * certificates.MAX_CERTIFICATE_BYTES),
                    other, bundle_of(good, predicateType="https://slsa.dev/provenance/v1"), bundle_of(good, predicate=[]),
                    bundle_of(good, subject=[]), bundle_of(good, subject=[{"name": SOURCE["path"], "digest": {"sha256": "0" * 64}}])):
            with self.assertRaises(certificates.Invalid, msg=str(bad)[:80]):
                certificates.read(bad)
        for path, value in ((("kind",), "arrangement"), (("value",), 5), (("case", "n"), "5"), (("date",), "today"), (("statement",), ""),
                            (("proof", "bytes"), True), (("proof", "bytes"), 0), (("proof", "commit"), "main"), (("proof", "repository"), "ada"),
                            (("proof", "path"), "../x.lean"), (("proof", "path"), "a/../x.lean"), (("proof", "path"), "x.py"),
                            (("proof", "path"), "a b.lean"), (("proof", "path"), "x.lean\n"), (("proof",), None)):
            claim = copy.deepcopy(good)
            holder = claim
            for key in path[:-1]:
                holder = holder[key]
            holder[path[-1]] = value
            with self.assertRaises(certificates.Invalid, msg=str((path, value))):
                certificates.read(bundle_of(claim) if isinstance(claim["proof"], dict) and "path" in claim["proof"]
                                  else bundle_of(good, predicate=claim))


class Deposits(unittest.TestCase):
    def test_a_certified_proof(self):
        rep = check_contribution(contribution(claim_of()), record_of("squinsqu", 5))
        self.assertEqual(rep.errors, [])
        self.assertEqual(rep.notes[0], "Lean proof of %d bytes, certified on 2026-12-22" % (len(PROOF) - 1))
        rep = check_contribution(contribution(claim_of(n=26, kind="lower_bound", value="5.6")), record_of("squinsqu", 26))
        self.assertEqual(rep.errors, [])

    def test_the_certificate_is_about_this_contribution(self):
        doc = contribution(claim_of())
        ten = claim_of(n=10)
        for changes, word in (({"case": dict(doc["case"], n=10), "value": ten["value"]}, "case"), ({"value": "2.7"}, "value"),
                              ({"certificate": bundle_of(ten)}, "case"),
                              ({"certificate": bundle_of(claim_of(kind="lower_bound", value="2"))}, "kind")):
            self.assertEqual(check_contribution(dict(doc, **changes)).errors, ["certificate: the certificate is about another %s" % word])
        for bad in (None, {}, "x"):
            self.assertEqual(check_contribution(dict(doc, certificate=bad)).errors, ["certificate: this is not a certificate"])
        del doc["certificate"]
        self.assertEqual(check_contribution(doc).errors, ["certificate: a proof is written in Lean, and sent with its certificate (lean/README.md)"])

    def test_the_statement_is_the_one_of_today(self):
        claim = dict(claim_of(), statement="0" * 64)
        self.assertIn("must be certified again", check_contribution(contribution(claim)).errors[0])

    def test_a_shape_added_for_other_cases_changes_nothing(self):
        doc, text = contribution(claim_of()), lean.DEFINITIONS.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(lean, "DEFINITIONS", Path(folder, "Definitions.lean")):
            lean.DEFINITIONS.write_text(text + "\n/-- Another shape. -/\ndef Rhombus (side : ℝ) : Set ℝ² :=\n  {p : ℝ² | |p 0| + |p 1| < side}\n", encoding="utf-8")
            self.assertEqual(check_contribution(doc).errors, [])
            lean.DEFINITIONS.write_text(text.replace("p 1 < side}", "p 1 ≤ side}"), encoding="utf-8")
            self.assertIn("must be certified again", check_contribution(doc).errors[0])


class Merging(unittest.TestCase):
    """From the deposit to the record, as the owner does it, on a copy of the data."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.data = Path(self.tmp.name)
        shutil.copy(ROOT / "data/families.json", self.data)
        # What these tests sign is not signed.
        signature = mock.patch.object(certificates, "check_signature")
        self.signature = signature.start()
        self.addCleanup(signature.stop)

    def add(self, claim, record=None, confirmed=(), **changes):
        path = self.data / "records/squinsqu" / ("%d.json" % claim["case"]["n"])
        if record or not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(dumps(record or record_of("squinsqu", claim["case"]["n"])), encoding="utf-8")
        deposit = self.data / "deposit"
        deposit.write_text(json.dumps({"id": 9, "created_at": "2026-12-22T10:00:00+00:00", "display_name": "x", "confirmed_names": list(confirmed),
                                       "payload": contribution(claim, **changes)}), encoding="utf-8")
        said = io.StringIO()
        with redirect_stdout(said):
            code = add_deposit.main([str(deposit), "--data", str(self.data)])
        self.assertEqual(check_file(str(path))[0].errors, [])
        new = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual({p.name for p in self.data.glob("certificates/*-%d-*.json" % claim["case"]["n"])},
                         {certificates.file_name(new["case"], kind, c["lean"]["sha256"]) for _w, c, kind, _v in certificates.lean_credits(new)})
        self.assertTrue(all(check_file(str(p))[0].ok for p in self.data.glob("certificates/*.json")))
        return code, said.getvalue(), new

    def test_the_shortest_proof_that_passes_is_the_best(self):
        five = record_of("squinsqu", 5)
        first = five["best"]["proved"]["name"]
        code, _said, new = self.add(claim_of(proof=b"x" * 900))
        self.assertEqual((code, new["best"]["proved"]["name"], new["credits"]["best_proof"]["name"]), (0, first, "ada"))
        self.assertEqual(new["credits"]["best_proof"], {
            "name": "ada", "date": "2026-12-22", "sources": [{"name": "GitHub", "url": certificates.proof_url(claim_of())}],
            "lean": {"sha256": hashlib.sha256(b"x" * 900).hexdigest(), "bytes": 900}})
        for size in (900, 901):
            code, said, _new = self.add(claim_of(proof=b"y" * size, owner="bob"))
            self.assertEqual(code, 1)
            self.assertIn("it is not shorter", said)
        # Comments do not count: neither those that are added nor those that are taken out.
        self.assertEqual(self.add(claim_of(proof=b"x" * 900 + b" -- and this is why /- it holds", owner="bob"))[0], 1)
        code, _said, new = self.add(claim_of(proof=b"/-- Bob's -/ " + b"y" * 886, owner="bob"))
        self.assertEqual(new["credits"]["best_proof"]["lean"]["bytes"], 899)
        self.assertEqual((code, new["credits"]["best_proof"]["name"], new["credits"]["first_lean_proof"]["name"]), (0, "bob", "ada"))
        code, said, new = self.add(claim_of(proof=b"z" * 5, owner="eve"))
        self.assertEqual((code, new["credits"]["best_proof"]["name"], new["credits"]["first_lean_proof"]["name"]), (0, "eve", "ada"))
        self.assertIn("credit dropped: best_proof (bob)", said)

    def test_the_first_proof_of_a_case(self):
        five = record_of("squinsqu", 5)
        del five["best"]["proved"]
        code, said, new = self.add(claim_of(), record=five)
        self.assertEqual((code, new["best"]["proved"]["name"], new["credits"]["best_proof"]), (0, "ada", None))
        self.assertIn("proof that", said)

    def test_a_paper_goes_with_a_proof(self):
        paper = "https://arxiv.org/abs/2601.00001"
        sources = self.add(claim_of(), paper=paper)[2]["credits"]["best_proof"]["sources"]
        self.assertEqual(sources, [{"name": "GitHub", "url": certificates.proof_url(claim_of())}, {"name": "arxiv.org", "url": paper, "note": "paper proof"}])

    def test_the_name_of_somebody_else(self):
        # An account of GitHub that takes the name of a person who is credited. Ada, the first one, is nobody yet.
        self.assertEqual(self.add(claim_of(n=10))[0], 0)
        fake = claim_of(owner="Frits-Gobel")
        five = record_of("squinsqu", 5)
        five["best"]["proved"] = {"name": "Frits G\u00f6bel"}
        code, said, new = self.add(fake, record=five)
        self.assertEqual((code, new), (3, five))
        self.assertTrue(said.startswith("nothing changed: name already credited: Frits-Gobel. If it is yours, "), said)
        self.assertTrue(said.endswith("If not, withdraw it.\n"), said)
        self.assertEqual(self.add(fake, confirmed=["Frits Gobel"])[0], 3)
        self.assertEqual(self.add(fake, confirmed=["Frits-Gobel"])[0], 0)
        # Its name is a credited one now, and its next proof is signed too.
        self.assertEqual(self.add(claim_of(n=10, proof=b"z", owner="Frits-Gobel"))[0], 0)

    def test_a_lower_bound(self):
        claim = claim_of(n=26, kind="lower_bound", value="5.6")
        code, _said, new = self.add(claim)
        self.assertEqual((code, new["credits"]["lower_bound"]["value"], new["credits"]["lower_bound"]["lean"]["bytes"]), (0, "5.6", len(PROOF) - 1))
        for bound, status in (("5.5", 1), ("5.6", 1), ("5.600001", 1), ("5.6000011", 0)):  # one more digit is not another bound
            self.assertEqual(self.add(claim_of(n=26, kind="lower_bound", value=bound, proof=b"z", owner="bob"))[0], status, bound)

    def test_one_file_may_prove_several_statements(self):
        eleven = record_of("squinsqu", 11)
        eleven["credits"]["lower_bound"] = None
        self.assertEqual(self.add(claim_of(n=5))[0], 0)
        self.assertEqual(self.add(claim_of(n=10))[0], 0)
        for bound in ("3.5", "3.6"):  # the same file, for a better bound
            code, _said, new = self.add(claim_of(n=11, kind="lower_bound", value=bound), record=eleven)
            self.assertEqual((code, new["credits"]["lower_bound"]["value"]), (0, bound))
            eleven = None
        # Sent again, or copied by another person.
        same = claim_of(n=11, kind="lower_bound", value="3.6")
        self.assertEqual(self.add(same)[:2], (0, "records/squinsqu/11.json: already there\n"))
        self.assertEqual(self.add(claim_of(n=11, kind="lower_bound", value="3.6", owner="eve"))[0], 1)
        self.assertEqual(len(list(self.data.glob("certificates/*.json"))), 3)
        for n in (5, 10, 11):
            self.assertEqual(check_file(str(self.data / "records/squinsqu" / ("%d.json" % n)))[0].errors, [])

    def test_a_proof_sent_again_from_elsewhere_changes_nothing(self):
        claim = claim_of()
        self.add(claim)
        before = {p: p.read_bytes() for p in self.data.rglob("*.json")}
        for elsewhere, status in (({"commit": "f" * 40}, 0), ({"repository": "ada/copies"}, 0), ({"repository": "eve/proofs"}, 1)):
            code, said, _new = self.add(dict(claim, proof=dict(claim["proof"], **elsewhere)))
            self.assertEqual((code, "already there" in said, "not shorter" in said), (status, not status, bool(status)))
            self.assertEqual({p: p.read_bytes() for p in self.data.rglob("*.json")}, before)

    def test_nothing_without_a_signature(self):
        for status, error in ((1, certificates.Invalid("forged")), (4, certificates.Unavailable("no network"))):
            self.signature.side_effect = error
            code, said, new = self.add(claim_of())
            self.assertEqual((code, said, new), (status, "nothing changed: %s\n" % error, record_of("squinsqu", 5)))

    def test_no_proof_when_the_pieces_fill_the_container(self):
        code, said, _new = self.add(claim_of(n=4))
        self.assertEqual((code, "no proof is needed" in said), (1, True))

    def test_a_record_and_its_certificates_go_together(self):
        self.add(claim_of())
        path, (kept,) = self.data / "records/squinsqu/5.json", self.data.glob("certificates/*.json")
        text = path.read_text(encoding="utf-8")
        path.write_text(text.replace('"bytes": %d' % (len(PROOF) - 1), '"bytes": 1'), encoding="utf-8")
        self.assertIn("is about something else", check_file(str(path))[0].errors[0])
        path.write_text(text, encoding="utf-8")
        moved = kept.rename(kept.with_name("0" * 64 + ".json"))
        self.assertIn("there is no certificate", check_file(str(path))[0].errors[0])
        self.assertIn("file name should be squinsqu-5-optimal-", check_file(str(moved))[0].errors[0])


class Certify(unittest.TestCase):
    """What certify.yml runs, but for the judge, who needs Lean."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.source = Path(self.tmp.name, "source")
        (self.source / "a").mkdir(parents=True)
        (self.source / "a/P.lean").write_bytes(PROOF)
        # A link in git, whatever the system: the text of the blob is where it leads.
        self.git("init", "-q")
        link = subprocess.run(["git", "-C", str(self.source), "hash-object", "-w", "--stdin"], input=b"/etc/passwd", capture_output=True, check=True)
        self.git("update-index", "--add", "--cacheinfo", "120000,%s,link.lean" % link.stdout.decode().strip())
        self.git("add", "a/P.lean")
        self.git("-c", "user.name=x", "-c", "user.email=x@example.com", "-c", "commit.gpgsign=false", "commit", "-q", "-m", "x")
        self.judged = []

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.source), "-c", "core.autocrlf=false", *args], check=True, capture_output=True)

    def run_it(self, accepted=True, **changes):
        out = Path(tempfile.mkdtemp(dir=self.tmp.name))
        env = {"FAMILY": "squinsqu", "N": "5", "KIND": "optimal", "BOUND": "", "PROOF": "a/P.lean", "REPOSITORY": "ada/proofs",
               "SOURCE": str(self.source), "OUT": str(out / "certify"), "MATHLIB": "m", "JUDGE": "judge",
               "GITHUB_OUTPUT": str(out / "output"), **changes}

        def judge(family, n, kind, value, proof, _env):
            self.judged.append((family["id"], n, kind, value, proof.read_bytes()))
            return {"accepted": accepted, "reason": "checked by Lean", "details": "fine\n::error::x ##[error]y\x1b[0m"}

        said = io.StringIO()
        with redirect_stdout(said):
            code = certify.main(env, judge)
        return code, said.getvalue(), out

    def test_an_accepted_proof(self):
        code, said, out = self.run_it()
        self.assertEqual(code, 0)
        claim = json.loads((out / "certify/claim.json").read_text(encoding="utf-8"))
        self.assertEqual(certificates.read(bundle_of(claim)), claim)
        self.assertEqual((claim["case"]["n"], claim["value"], claim["proof"]["sha256"], claim["proof"]["path"]),
                         (5, lean.record_value("squinsqu", 5), hashlib.sha256(PROOF).hexdigest(), "a/P.lean"))
        self.assertEqual((out / "output").read_text(encoding="utf-8"),
                         "path=a/P.lean\nsha256=%s\nname=squinsqu-5-optimal.certificate.json\n" % hashlib.sha256(PROOF).hexdigest())
        # What a proof writes is no order for GitHub.
        self.assertTrue(all(line.startswith("| ") and "##[" not in line and line.isprintable() for line in said.splitlines()), said)

    def test_nothing_is_written_otherwise(self):
        for accepted, code in ((False, 1), (None, 2)):
            got, _said, out = self.run_it(accepted)
            self.assertEqual((got, (out / "certify/claim.json").exists(), (out / "output").exists()), (code, False, False))

    def test_what_is_never_judged(self):
        self.judged.clear()
        for changes in ({"FAMILY": "x"}, {"N": "-1"}, {"N": "0"}, {"N": "5.0"}, {"N": "999999"}, {"KIND": "arrangement"}, {"KIND": "--no-sandbox"},
                        {"BOUND": "2"}, {"KIND": "lower_bound"}, {"KIND": "lower_bound", "BOUND": "--no-sandbox"}, {"KIND": "lower_bound", "BOUND": "1/0"},
                        {"N": "17"},  # only the first digits of this record are known
                        {"PROOF": "--no-sandbox"}, {"PROOF": "../x.lean"}, {"PROOF": "/etc/x.lean"}, {"PROOF": "missing.lean"}, {"PROOF": "a/P.lean\nx=1"},
                        {"REPOSITORY": "ada"}, {"REPOSITORY": "ada/../x"}):
            code, said, _out = self.run_it(**changes)
            self.assertEqual((code, self.judged), (1, []), changes)
            self.assertTrue(said.startswith("| "))

    def test_a_link_is_not_followed(self):
        self.run_it(PROOF="link.lean")
        self.assertEqual(self.judged[-1][-1], b"/etc/passwd")


class Owners(unittest.TestCase):
    """What GitHub says of an account. Nothing is asked for real."""

    def setUp(self):
        certificates._owner_type.cache_clear()
        self.addCleanup(certificates._owner_type.cache_clear)

    def ask(self, answer, env={}):
        with mock.patch("urllib.request.urlopen", side_effect=[answer]) as asked, mock.patch.dict("os.environ", env, clear=True):
            return certificates._owner_type("7"), asked.call_args[0][0]

    def test_the_answers(self):
        said, request = self.ask(io.BytesIO(b'{"type": "Organization"}'))
        self.assertEqual((said, request.full_url, request.unredirected_hdrs), ("Organization", "https://api.github.com/user/7", {}))
        self.assertEqual(certificates._owner_type("7"), "Organization")  # not asked twice

    def test_a_token_is_for_github_only(self):
        _said, request = self.ask(io.BytesIO(b'{"type": "User"}'), {"GH_TOKEN": "secret"})
        self.assertEqual((request.headers, request.unredirected_hdrs), ({}, {"Authorization": "Bearer secret"}))

    def test_no_such_account(self):
        self.assertIsNone(self.ask(urllib.error.HTTPError("u", 404, "Not Found", {}, None))[0])

    def test_no_answer_says_nothing_of_the_certificate(self):
        for answer in (urllib.error.HTTPError("u", 403, "rate limit exceeded", {}, None), urllib.error.HTTPError("u", 429, "", {}, None),
                       urllib.error.HTTPError("u", 502, "", {}, None), urllib.error.URLError("no network"), TimeoutError(),
                       io.BytesIO(b"<html>"), io.BytesIO(b"[]"), io.BytesIO(b"{}")):
            with self.assertRaises(certificates.Unavailable, msg=answer):
                self.ask(answer)

    def test_the_number_in_a_signature(self):
        def certificate(raw, oid=certificates.OWNER_NUMBER):
            extension = mock.Mock()
            extension.oid.dotted_string, extension.value.value = oid, raw
            return mock.Mock(extensions=[extension])

        self.assertEqual(certificates._owner_number(certificate(b"\x0c\x03123")), "123")
        for bad in (certificate(b"123"), certificate(b"\x0c\x04123"), certificate(b"\x0c\x03../"), certificate(b"\x0c\x00"),
                    certificate(b"\x0c\x03123", "1.3.6.1.4.1.57264.1.15"), mock.Mock(extensions=[])):
            with self.assertRaises(certificates.Invalid):
                certificates._owner_number(bad)


@unittest.skipUnless(sigstore, "needs the library of Sigstore, see requirements-certificates.txt")
class Signatures(unittest.TestCase):
    """With real signatures of GitHub. uv (astral-sh/uv, dist-manifest.json) was signed by its own workflow, at its
    branch main; aqua (aquaproj/aqua 2.66.6) by the workflow of another repository, at a commit: our case, and the
    form that a workflow changed in a fork of ours would give."""

    UV = "https://github.com/astral-sh/uv/.github/workflows/release.yml@refs/heads/main"
    AQUA = "https://github.com/suzuki-shunsuke/go-release-workflow/.github/workflows/release.yaml@"

    def setUp(self):
        # These two belong to organizations: here, GitHub says otherwise.
        owner = mock.patch.object(certificates, "_owner_type", return_value="User")
        self.owner = owner.start()
        self.addCleanup(owner.stop)

    def load(self, name):
        return json.loads((ROOT / "tests/attestations" / (name + ".json")).read_text(encoding="utf-8"))

    def refused(self, bundle, workflow=certificates.WORKFLOW):
        with self.assertRaises(certificates.Invalid):
            certificates.check_signature(bundle, workflow)

    def test_the_signer_is_compared_whole(self):
        certificates.check_signature(self.load("uv"), self.UV)
        certificates.check_signature(self.load("aqua"), self.AQUA + "a5826a4c2f839241dd5771d1db5a79e765e47243")
        for other in (self.UV[:-1], self.UV.replace("main", "main2"), self.UV.replace("uv", "ruff"), self.UV.partition("@")[0], certificates.WORKFLOW):
            self.refused(self.load("uv"), other)
        for other in (self.AQUA + "refs/heads/main", self.AQUA, self.AQUA[:-1]):
            self.refused(self.load("aqua"), other)

    def test_the_repository_of_a_person(self):
        certificates.check_signature(self.load("uv"), self.UV)
        self.owner.assert_called_once_with("115962839")  # astral-sh
        for kind, words in (("Organization", "not to an organization"), (None, "an account that is gone"), ("Bot", "personal account")):
            self.owner.return_value = kind
            with self.assertRaisesRegex(certificates.Invalid, words):
                certificates.check_signature(self.load("uv"), self.UV)
        self.owner.side_effect = certificates.Unavailable("no network")
        with self.assertRaises(certificates.Unavailable):
            certificates.check_signature(self.load("uv"), self.UV)

    def test_nobody_is_asked_about_a_forgery_or_at_each_push(self):
        self.refused(self.load("uv"))
        certificates.check_signature(self.load("uv"), self.UV, owner=False)
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(certificates, "check_signature") as check, redirect_stdout(io.StringIO()):
            path = Path(folder, "c.json")
            path.write_text(json.dumps(bundle_of(claim_of())), encoding="utf-8")
            for options, owner in (([], False), (["--owners"], True)):
                self.assertEqual(check_certificates.main([folder, *options]), 0)
                self.assertEqual(check.call_args[1], {"owner": owner})
        self.owner.assert_not_called()

    def test_nothing_can_be_changed(self):
        envelope = self.load("uv")["dsseEnvelope"]
        payload = json.loads(base64.b64decode(envelope["payload"]))
        payload["subject"][0]["digest"]["sha256"] = "0" * 64
        for changes in ({"payload": base64.b64encode(json.dumps(payload).encode()).decode()},
                        {"signatures": self.load("aqua")["dsseEnvelope"]["signatures"]}, {"payloadType": "text/plain"}):
            self.refused(dict(self.load("uv"), dsseEnvelope=dict(envelope, **changes)), self.UV)
        self.refused(dict(self.load("uv"), verificationMaterial=self.load("aqua")["verificationMaterial"]), self.UV)
        self.refused(bundle_of(claim_of()))

    def test_a_broken_certificate_is_refused_too(self):
        good = self.load("uv")
        self.refused(dict(good, dsseEnvelope=dict(good["dsseEnvelope"], signatures=[])), self.UV)
        for raw in ("", "AAAA", "%"):
            self.refused(dict(good, verificationMaterial=dict(good["verificationMaterial"], certificate={"rawBytes": raw})), self.UV)

    def test_the_numbers_may_be_texts(self):
        """The site sends them so: the database takes no large number."""
        def texts(o):
            if isinstance(o, dict):
                return {k: texts(v) for k, v in o.items()}
            return [texts(v) for v in o] if isinstance(o, list) else str(o) if type(o) is int else o

        certificates.check_signature(texts(self.load("uv")), self.UV)


if __name__ == "__main__":
    unittest.main()
