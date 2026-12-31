"""tools/check_deposits.py: the deposits that wait, against a database that the tests make up."""
import contextlib
import gzip
import http.server
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import unittest
import urllib.error
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "tests")]

import check_deposits  # noqa: E402
import storage  # noqa: E402
from certified import claim_of, contribution  # noqa: E402

from packing_verify.deposits import useless_from  # noqa: E402

CASE = {"piece": "domino", "container": "square", "n": 1}
LINK = "https://arxiv.org/abs/2601.00001"
SLOTS = ("first_lean_proof", "best_proof", "lower_bound")
TIGHTENED = check_deposits.Tools.tightened
COUNTS = "%d deposits: %d valid, %d refused, %d no smaller than another one, %d taken back meanwhile, %d that could not be checked"

# Stands for the verifier where it is missing: the comment of a deposit says what happens.
STUB = {
    "__init__.py": "",
    "records.py": """
        import os, sys, time

        def record_path(data, case):
            return data / "records" / "dominsqu" / ("%d.json" % case["n"])

        class Report:
            def __init__(self):
                self.errors, self.notes = [], ["a note"]

            ok = property(lambda self: not self.errors)

            def error(self, where, message):
                self.errors.append("%s: %s" % (where, message))

        def check_submission(deposit, name):
            what = deposit["comment"] if isinstance(deposit, dict) else "invalid"
            rep = Report()
            if what == "crash":
                raise TypeError("first line\\n::error::second line")
            if what == "silent crash":
                sys.exit(3)
            if what == "no file":
                open("lean/missing.lean")
            if what == "hang":
                time.sleep(60)
            if what == "environment":
                rep.errors = sorted(os.environ)
                return rep, 2
            if what != "valid" and what != "crash later":
                rep.errors = [what] * 30
            return rep, 2
        """,
    "certificates.py": """
        import time

        class Invalid(Exception):
            pass

        class Unavailable(Exception):
            pass

        def check_signature(certificate):
            if certificate == "hang":
                time.sleep(60)
            if certificate == "crash":
                raise TypeError("crash")
            if certificate != "signed":
                raise {"forged": Invalid, "no network": Unavailable}[certificate](certificate)
        """,
    "deposits.py": """
        from fractions import Fraction

        from .records import Report

        CONTRIBUTION_FORMAT = "packing-arena-contribution-1"

        def check_contribution(deposit, record=None):
            rep = Report()
            if record and "bound" in deposit:
                rep.errors = ["above %s" % record["best"]["value"]]
            return rep

        def useless_from(record):
            return Fraction(record["best"]["value"]) + 1

        def outcome(deposit, record, checked=False):
            if deposit["comment"] == "crash later":
                raise ArithmeticError("cannot tell")
            return "record"
        """,
    "rows.py": """
        import json

        from .records import record_path

        def on_file(data, case):
            path = record_path(data, case)
            return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else None
        """,
}


def packing(side="2", **changes):
    """One domino at the bottom left: valid for every side of at least 2."""
    return dict({"format": "packing-arena-submission-1", "case": CASE,
                 "certificate": {"side": side, "placements": [{"x": "1", "y": "1/2"}]}}, **changes)


def proof(**changes):
    own = {"value": "3"} if changes.get("kind", "optimality") == "optimality" else {}
    return dict({"format": "packing-arena-contribution-1", "case": CASE, "kind": "optimality", "certificate": "signed", **own}, **changes)


def certified(kind="optimality", value="3", owner="ada-l", n=1, family="dominsqu", **changes):
    """A proof, about one domino by default. Its signature is not checked (see RealVerifier)."""
    return contribution(claim_of(family, n, "optimal" if kind == "optimality" else kind, value, owner=owner), **changes)


class FakeDatabase:
    """The functions check_... of the database of the site, and the deposits, all pending. Payloads are kept as JSON text.
    The files of the storage are here as well, where the site has put the certificates of the packings."""

    def __init__(self, *payloads):
        self.unwritable, self.begins, self.asked, self.order, self.failures, self.at_work = set(), True, [], [], {}, None
        self.files, self.room, self.unstored, self.batch = {}, 1000, set(), 10
        self.gone, self.lost, self.rows = set(), set(), {}
        for i, payload in enumerate(payloads, 1):
            self.arrive(i, payload)

    def arrive(self, i, payload, who="u"):
        """As functions/api/submit.ts of the site does it."""
        payload = json.loads(payload) if isinstance(payload, str) else payload
        if isinstance(payload, dict) and payload.get("format") == "packing-arena-submission-1" and isinstance(payload.get("certificate"), dict):
            self.files[i] = payload["certificate"]
            payload = dict(payload, certificate={k: v for k, v in payload["certificate"].items() if k != "placements"})
        self.rows[i] = {"id": i, "who": who, "status": "pending", "payload": json.dumps(payload)}

    def __call__(self, function, **body):
        self.asked.append((function, body))
        if body.get("deposit") in self.lost and function == "check_write":  # its answer: request() asks again
            self.check_write(**body)
        return json.dumps(getattr(self, function)(**body)).encode() if function != "check_read" else self.check_read(**body)

    def check_begin(self, scheduled):
        self.at_work = self.begins
        return sum(r["status"] == "pending" for r in self.rows.values()) if self.begins else None

    def check_next(self, late, seen, machine, machines):
        def of(row):
            try:
                payload = json.loads(row["payload"])
                family = "%s %s" % (payload["case"]["piece"], payload["case"]["container"])  # always a text
                return {"family": family, "n": payload["case"]["n"], "side": payload["certificate"]["side"]}
            except (AttributeError, KeyError, TypeError):  # a payload is any JSON
                return {"family": "", "n": 0, "side": None}

        return [{"id": r["id"], "who": r["who"], **of(r)} for r in sorted(self.rows.values(), key=lambda r: r["id"])
                if r["status"] == "pending" and r["who"] not in late and r["id"] not in seen and r["id"] % machines == machine][:self.batch]

    def check_read(self, deposit):
        self.order.append(deposit)
        row = self.rows[deposit]
        return ('{"payload": %s}' % row["payload"] if row["status"] == "pending" else "null").encode()

    def check_write(self, deposit, result, ref, report=None, note=None, certificate=None):
        if deposit in self.unwritable:
            raise urllib.error.HTTPError("check_write", 400, "Bad Request", {}, None)
        row = self.rows[deposit]
        if row["status"] != "pending":
            self.forget(deposit)
            return row["status"] == result
        row.update(status=result, report=json.loads(json.dumps(report)), note=note, ref=ref)
        if certificate:
            assert "placements" not in certificate, "coordinates for the database"
            row["payload"] = json.dumps(dict(json.loads(row["payload"]), certificate=certificate))
        self.forget(deposit)
        return True

    def forget(self, deposit):
        if self.rows[deposit]["status"] not in ("pending", "verified"):
            self.gone.add(deposit)

    def check_erase(self, erased):
        self.gone -= set(erased)
        return sorted(self.gone)[:2]

    def check_storage(self, files):
        if files > self.room:
            return False
        self.room -= files
        return True

    def put(self, deposit, certificate, count):
        count()
        if deposit in self.unstored:
            raise urllib.error.HTTPError("%d.json" % deposit, 503, "Service Unavailable", {}, None)
        self.files[deposit] = json.loads(json.dumps(certificate))

    def get(self, deposit):
        if deposit in self.unstored:
            raise urllib.error.HTTPError("%d.json" % deposit, 503, "Service Unavailable", {}, None)
        return self.files.get(deposit)

    def delete(self, deposit):
        if deposit in self.unstored:
            raise urllib.error.HTTPError("%d.json" % deposit, 503, "Service Unavailable", {}, None)
        self.files.pop(deposit, None)

    def whole(self, deposit):
        """The payload of a deposit, with the coordinates that are in the storage."""
        payload = json.loads(self.rows[deposit]["payload"])
        return dict(payload, certificate=self.files[deposit]) if deposit in self.files else payload

    def patched(self):
        """In place of the database and of the storage."""
        stack = contextlib.ExitStack()
        stack.enter_context(mock.patch.object(check_deposits, "request", self))
        stack.enter_context(mock.patch.multiple(storage, put=self.put, get=self.get, delete=self.delete))
        return stack

    def check_failed(self, deposit, why):
        if self.rows[deposit]["status"] == "pending":
            self.failures[deposit] = why
        else:
            self.forget(deposit)

    def check_end(self):
        self.at_work = False


class Checkout(unittest.TestCase):
    """A folder like this repository, with the record of one domino."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.data = self.dir / "data"
        self.record_file = self.data / "records" / "dominsqu" / "1.json"
        self.record_file.parent.mkdir(parents=True)
        families = [{"id": "dominsqu", "piece": "domino", "container": "square", "logo_n": 1}]
        (self.data / "families.json").write_text(json.dumps({"format": "packing-arena-families-1", "n_max": 2, "families": families}), encoding="utf-8")
        self.write_record("3")
        (self.dir / "tools").mkdir()
        shutil.copy(ROOT / "tools" / "check_one.py", self.dir / "tools")
        self.addCleanup(mock.patch.stopall)
        mock.patch.object(check_deposits, "CHECK_ONE", self.dir / "tools" / "check_one.py").start()
        mock.patch.object(check_deposits, "WORKERS", 1).start()  # in the order of the queue: see test_several_processors
        # A loose domino says more of the comparison with a record than a tight one: see Tightened.
        self.tightened = mock.patch.object(check_deposits.Tools, "tightened", return_value=None).start()
        mock.patch.object(check_deposits, "tightener", return_value=(sys.executable, "-c", "print('null')")).start()
        self.records = mock.patch.object(check_deposits, "Records").start()  # see RecordsOnDemand

    def write_stub(self):
        (self.dir / "packing_verify").mkdir()
        for name, code in STUB.items():
            (self.dir / "packing_verify" / name).write_text(textwrap.dedent(code), encoding="utf-8")

    def write_record(self, value, certificate=None, case=CASE):
        best = {"value": value, "found": {"name": "Bob", "date": "2020"}, "sources": [{"name": "Somewhere"}]}
        if certificate:
            best["certificate"] = certificate
        self.record = {"format": "packing-arena-record-1", "case": case, "best": best, "credits": dict.fromkeys(SLOTS)}
        self.record_file.write_text(json.dumps(self.record), encoding="utf-8")

    def check(self, database, expected=0, **more):
        """A run, with its machines one after the other; the lines that they printed. It never leaves the database without a word."""
        output = self.dir / "output"
        env = {"SUPABASE_URL": "https://x.invalid", "SUPABASE_ANON_KEY": "k", "CHECK_KEY": "secret", "VERIFY_REF": "abc", "GITHUB_OUTPUT": str(output), **more}
        with database.patched(), mock.patch.dict(os.environ, env), contextlib.redirect_stdout(io.StringIO()) as out:
            try:
                self.assertEqual(check_deposits.main("begin"), 0)
                self.machines = json.loads(output.read_text(encoding="utf-8").splitlines()[-1].removeprefix("machines="))
                self.assertEqual(max([0, *(self.machine(i) for i in self.machines)]), expected)
            finally:  # as the workflow does
                self.assertEqual(check_deposits.main("end"), 0)
        return out.getvalue().splitlines()

    def machine(self, number):
        with mock.patch.dict(os.environ, {"MACHINE": str(number), "MACHINES": str(len(self.machines))}):
            return check_deposits.main("check")


class Batch(Checkout):
    """One deposit never prevents the next ones from being handled."""

    def setUp(self):
        super().setUp()
        self.write_stub()

    def packing(self, comment):
        return packing(comment=comment)

    def test_reports(self):
        db = FakeDatabase(self.packing("wrong " * 100), self.packing("valid"), packing("3", comment="valid", case=dict(CASE, n=2)),
                          self.packing("crash later"))
        self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["rejected", "verified", "verified", "verified"])
        reports = [r["report"] for r in db.rows.values()]
        self.assertEqual(reports[0]["errors"], [("wrong " * 100)[:300]] * 20)
        self.assertEqual(reports[1], {"errors": [], "notes": ["a note"], "side": "2", "outcome": "record", "compared": "better than 3"})
        self.assertEqual((reports[2]["outcome"], reports[2]["compared"]), ("first", "no record yet"))
        self.assertEqual(reports[3]["compared"], "unknown (verifier error: ArithmeticError: cannot tell)")
        self.assertNotIn("outcome", reports[3])
        self.assertEqual({r["ref"] for r in db.rows.values()}, {"abc"})

    def test_a_proof_is_checked_against_the_record(self):
        db = FakeDatabase(proof(), proof(bound="4"), proof(case=dict(CASE, n=2)))
        self.check(db)
        self.assertEqual([r["report"] for r in db.rows.values()], [
            {"errors": [], "notes": ["a note"]}, {"errors": ["above 3"], "notes": ["a note"]},
            {"errors": ["case: there is no record for this case"], "notes": ["a note"]}])
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected", "rejected"])

    def test_a_certificate_must_be_signed(self):
        db = FakeDatabase(proof(certificate="signed"), proof(certificate="forged"), proof(certificate="crash"), proof(certificate="forged", bound="4"))
        self.check(db)
        self.assertEqual([r["report"]["errors"] for r in db.rows.values()],
                         [[], ["certificate: forged"], ["verifier error: TypeError: crash"], ["above 3"]])
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected", "rejected", "rejected"])

    def test_a_signature_that_cannot_be_checked_rejects_nothing(self):
        db = FakeDatabase(proof(certificate="no network"), proof(certificate="hang"), proof(certificate="signed"))
        with mock.patch.object(check_deposits, "TIME_LIMIT_S", 4):
            lines = self.check(db, expected=1)
        self.assertEqual([r["status"] for r in db.rows.values()], ["pending", "pending", "verified"])
        self.assertEqual(db.failures, {1: "ConnectionError: no network", 2: "TooLong: the verification took longer than 4 s"})
        self.assertEqual(lines, [COUNTS % (3, 1, 0, 0, 0, 2)])

    def test_deposits_that_break_the_verifier(self):
        # The database lets in any other JSON, but for long numbers and a deep nesting.
        db = FakeDatabase(self.packing("crash"), self.packing("silent crash"), "7", "null", "[" * 40 + "]" * 40, self.packing("valid"))
        self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["rejected"] * 5 + ["verified"])
        errors = [row["report"]["errors"][0] for row in db.rows.values() if row["status"] == "rejected"]
        self.assertRegex(errors[0] + errors[1], "^verifier error: .*verifier error: .")
        self.assertEqual(errors[2:], ["invalid"] * 3)

    def test_a_file_that_is_missing_here_refuses_nothing(self):
        """A deposit that is refused is erased: it is not for a fault of this machine."""
        db = FakeDatabase(self.packing("no file"), self.packing("valid"))
        self.check(db, expected=1)
        self.assertEqual([r["status"] for r in db.rows.values()], ["pending", "verified"])
        self.assertRegex(db.failures[1], "^OSError: the verifier: FileNotFoundError: .*missing.lean")

    def test_the_verifier_does_not_get_the_key(self):
        db = FakeDatabase(self.packing("environment"))
        with mock.patch.dict(os.environ, {"A_PLAIN_VARIABLE": "1", "R2_KEY": "k", "R2_SECRET": "s", "R2_BUCKET": "b"}, clear=True):
            self.check(db)
        names = [name.upper() for name in db.rows[1]["report"]["errors"]]
        self.assertIn("A_PLAIN_VARIABLE", names)
        self.assertFalse([name for name in names if "SUPABASE" in name or "R2_" in name])

    def test_time_limit(self):
        db = FakeDatabase(self.packing("hang"), self.packing("valid"))
        with mock.patch.object(check_deposits, "TIME_LIMIT_S", 4):
            self.check(db)
        self.assertEqual(db.rows[1]["report"], {"errors": ["the verification took longer than 4 s"], "notes": []})
        self.assertEqual([r["status"] for r in db.rows.values()], ["rejected", "verified"])

    def test_a_result_that_cannot_be_written(self):
        db = FakeDatabase(*[self.packing("valid")] * 3)
        db.unwritable = {2}
        self.assertEqual(self.check(db, expected=1), [COUNTS % (3, 2, 0, 0, 0, 1)])
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "pending", "verified"])
        self.assertEqual(db.failures, {2: "HTTPError: HTTP Error 400: Bad Request"})

    def test_the_coordinates_of_a_valid_packing_stay_in_the_storage(self):
        db = FakeDatabase(self.packing("valid"), self.packing("wrong"), proof())
        self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected", "verified"])
        self.assertEqual((db.files, db.gone), ({1: packing()["certificate"]}, set()))
        self.assertEqual(json.loads(db.rows[1]["payload"]), packing(comment="valid", certificate={"side": "2"}))
        self.assertEqual(json.loads(db.rows[3]["payload"]), proof())

    def test_a_packing_taken_back_during_its_check_leaves_no_file(self):
        self.tightened.return_value = {"payload": self.packing("valid"), "gains": True}
        for tight in (True, False):
            db, write = FakeDatabase(self.packing("valid")), FakeDatabase.check_write

            def taken_back(deposit, **more):
                db.rows[deposit]["status"] = "withdrawn"  # and another run has erased the file
                return write(db, deposit, **more)

            db.check_write = taken_back
            self.assertEqual(self.check(db), [COUNTS % (1, 0, 0, 0, 1, 0)])
            self.assertEqual((db.files, db.rows[1]["status"]), ({}, "withdrawn"))
            self.tightened.return_value = None

    def test_an_answer_that_is_lost(self):
        """What the database has written is what counts: a valid packing keeps its coordinates."""
        db = FakeDatabase(self.packing("valid"), self.packing("wrong"), proof())
        db.lost = {1, 2, 3}
        self.assertEqual(self.check(db), [COUNTS % (3, 2, 1, 0, 0, 0)])
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected", "verified"])
        self.assertEqual(db.files, {1: packing()["certificate"]})

    def test_coordinates_that_are_not_there(self):
        db = FakeDatabase(*[self.packing("valid")] * 3)
        del db.files[1], db.files[2]
        read = db.check_read

        def check_read(deposit):  # the second one is taken back between two questions
            said = read(deposit)
            if deposit == 2:
                db.rows[2]["status"] = "withdrawn"
            return said

        db.check_read = check_read
        self.assertEqual(self.check(db, expected=1), [COUNTS % (3, 1, 0, 0, 1, 1)])
        # The run fails, but the packings of the others do not wait for that one for ever.
        self.assertEqual([r["status"] for r in db.rows.values()], ["declined", "withdrawn", "verified"])
        self.assertEqual((db.rows[1]["note"], db.failures), ("its coordinates did not arrive: send it again", {1: "its coordinates are not in the storage"}))

    def test_the_files_that_nobody_needs(self):
        db = FakeDatabase(*[self.packing("wrong")] * 5, self.packing("valid"))
        db.files.update({n: {} for n in range(10, 17)})
        db.gone = set(range(10, 17))  # replaced, taken back...
        with mock.patch.multiple(check_deposits, A_MACHINE_FOR=2):
            self.check(db)
        # The first machine does it, before the other two have refused theirs: here they come one after the other.
        self.assertEqual((self.machines, sorted(db.files), db.gone), ([0, 1, 2], [1, 2, 4, 5, 6], {1, 2, 4, 5}))
        # What cannot be erased is for the next run, and it alone.
        db.unstored = {2}
        db.arrive(7, self.packing("valid"))
        self.assertEqual(self.check(db, expected=1), ["Files that nobody needs are still there: HTTPError", COUNTS % (1, 1, 0, 0, 0, 0)])
        self.assertEqual((sorted(db.files), db.gone), ([2, 4, 5, 6, 7], {2, 4, 5}))
        db.unstored = set()
        db.arrive(8, self.packing("valid"))
        self.check(db)
        self.assertEqual((sorted(db.files), db.gone), ([6, 7, 8], set()))

    def test_a_storage_that_does_not_answer(self):
        db = FakeDatabase(*[self.packing("valid")] * 3)
        db.unstored = {2}
        self.assertEqual(self.check(db, expected=1), [COUNTS % (3, 2, 0, 0, 0, 1)])
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "pending", "verified"])
        self.assertEqual((sorted(db.files), db.failures), ([1, 2, 3], {2: "HTTPError: HTTP Error 503: Service Unavailable"}))

    def test_no_file_that_would_be_paid(self):
        self.tightened.return_value = {"payload": self.packing("valid"), "gains": True}
        db = FakeDatabase(*[self.packing("valid")] * 14)
        db.room = 10
        self.assertEqual(self.check(db, expected=1), [COUNTS % (14, 10, 0, 0, 0, 4)])
        self.assertEqual(set(db.failures.values()), {"RuntimeError: the storage has had all the files that a month has for nothing"})
        db = FakeDatabase(*[self.packing("valid")] * 14)
        self.check(db)
        self.assertEqual([body for name, body in db.asked if name == "check_storage"], [{"files": 10}] * 2)

    def test_an_answer_that_is_not_a_deposit(self):
        """What is refused is erased: nothing is, for a fault of the database or of the way between them."""
        for answer in (b"[]", b'[{"payload": {}}]', b'{"message": "x"}', b"", json.dumps(self.packing("valid")).encode()):
            db = FakeDatabase(self.packing("valid"))
            db.check_read = lambda deposit, answer=answer: answer
            self.assertEqual(self.check(db, expected=1), [COUNTS % (1, 0, 0, 0, 0, 1)])
            self.assertEqual((db.rows[1]["status"], db.failures), ("pending", {1: "ValueError: the answer of the database is not a deposit"}))

    def order(self, db):
        self.check(db)
        return db.order

    def test_only_pending_deposits_oldest_first(self):
        db = FakeDatabase(*[self.packing("valid")] * 4)
        db.rows[1]["status"] = "approved"
        db.rows = {i: db.rows[i] for i in (4, 2, 3, 1)}
        db.batch = 2
        self.assertEqual(self.order(db), [2, 3, 4])
        self.assertEqual(db.rows[1]["status"], "approved")

    def test_a_deposit_that_arrives_during_the_run(self):
        db, handle = FakeDatabase(self.packing("valid")), check_deposits.handle

        def arrives(*args):
            if 2 not in db.rows:
                db.arrive(2, self.packing("valid"))
            return handle(*args)

        with mock.patch.object(check_deposits, "handle", arrives):
            self.assertEqual(self.order(db), [1, 2])

    def test_a_user_who_takes_long(self):
        """The other ones come first, then the run goes on with this one."""
        for batch in (1, 10):  # looked at before each deposit, and not once for ten of them
            db = FakeDatabase(*[self.packing("valid")] * 4)
            db.rows[4]["who"] = "another"
            db.batch = batch
            with mock.patch.object(check_deposits, "USER_TIME_S", 1e-9):
                self.assertEqual(self.order(db), [1, 4, 2, 3])

    def test_a_run_has_an_end(self):
        db = FakeDatabase(self.packing("valid"))
        with mock.patch.object(check_deposits, "RUN_TIME_S", 0):
            self.assertEqual(self.order(db), [])
        self.assertEqual(db.rows[1]["status"], "pending")

    def test_a_queue_that_cannot_be_read(self):
        """What is checked before that is published all the same."""
        db, asked = FakeDatabase(self.packing("valid"), self.packing("valid")), []

        def check_next(read=db.check_next, **more):
            asked.append(more)
            if len(asked) == 2:
                raise OSError("no network")
            return read(**more)

        db.check_next, db.batch = check_next, 1
        self.assertEqual(self.check(db, expected=1), ["The run stopped before its end: OSError", COUNTS % (1, 1, 0, 0, 0, 0)])
        self.assertEqual(([r["status"] for r in db.rows.values()], db.at_work), (["verified", "pending"], False))

    def test_several_processors(self):
        """Each deposit once, two at the same time: each of these waits for the other one."""
        both, handle = threading.Barrier(2, timeout=30), check_deposits.handle

        def together(*args):
            both.wait()
            return handle(*args)

        db = FakeDatabase(*[self.packing("valid"), self.packing("crash")] * 3)
        with mock.patch.object(check_deposits, "WORKERS", 2), mock.patch.object(check_deposits, "handle", together):
            self.assertEqual(sorted(self.order(db)), [1, 2, 3, 4, 5, 6])
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected"] * 3)

    def test_several_machines(self):
        """As many as what waits is worth, at the same time, and each deposit is for one of them: a second one would erase its coordinates."""
        for waiting, worth in ((0, 0), (1, 1), (3, 1), (4, 2), (7, 3), (30, 4)):
            db = FakeDatabase(*[self.packing("valid")] * waiting)
            with mock.patch.multiple(check_deposits, A_MACHINE_FOR=3, MOST_MACHINES=4), mock.patch.object(self, "machine", return_value=0):
                self.check(db)
            self.assertEqual(self.machines, list(range(worth)))
        db = FakeDatabase(*[self.packing("valid"), self.packing("wrong")] * 5)
        together = threading.Barrier(3, timeout=30)

        def work(machine):
            queue = check_deposits.Queue(mock.Mock(), machine, 3)
            together.wait()
            check_deposits.work(queue, check_deposits.Room())
            return sum(queue.results.values())

        with db.patched(), mock.patch.dict(os.environ, {"CHECK_KEY": "secret"}), ThreadPoolExecutor(3) as pool:
            seen = list(pool.map(work, range(3)))
        self.assertEqual((seen, sorted(db.order)), ([3, 4, 3], list(range(1, 11))))
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected"] * 5)

    def test_a_program_for_many_deposits(self):
        db, started = FakeDatabase(*[self.packing(c) for c in ("valid", "crash", "valid", "silent crash", "valid")]), []
        with mock.patch.object(check_deposits.subprocess, "Popen", side_effect=lambda *a, popen=subprocess.Popen, **k: started.append(k["stderr"]) or popen(*a, **k)):
            self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "rejected", "verified", "rejected", "verified"])
        # The first look at both programs, then one that stops once. What they complain of may quote a deposit: it never goes to the log.
        self.assertEqual((len(started), started[:2]), (4, [subprocess.PIPE] * 2))
        self.assertTrue(all(words.closed for words in started[2:]))

    def test_what_no_longer_beats_the_record(self):
        """The database refuses such a packing when it is sent: here the record came later."""
        def of(side, **changes):
            return dict(self.packing("crash"), format="packing-arena-submission-1", certificate={"side": side, **changes})

        db = FakeDatabase(of("4"), of("8.5", unit="2"), of("3.99"), of("sqrt(99)"), of("4", unit="0"), dict(of("4"), case=dict(CASE, n=2)),
                          dict(of("4"), format="packing-arena-contribution-1"))
        self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["declined"] * 2 + ["rejected"] * 5)
        self.assertEqual(db.rows[1]["note"], "the record of this case is 3 now: this packing is not smaller")
        self.assertIsNone(db.rows[1]["report"])

    def test_a_packing_without_some_pieces_is_not_checked(self):
        def of(n, side, comment="valid", user="u", **changes):
            payload = dict(self.packing(comment), format="packing-arena-submission-1", case=dict(CASE, n=n), certificate={"side": side})
            return dict(payload, **changes), user

        sent = [of(9, "2.5"), of(8, "2.5"), of(7, "2.6"), of(6, "2.4"), of(5, "2.5"), of(5, "2.5", user="v"), of(4, "sqrt(6)"),
                of(4, "2.5", case=dict(CASE, piece="tan", n=4))]
        db = FakeDatabase(*[payload for payload, _user in sent])
        for row, (_payload, user) in zip(db.rows.values(), sent):
            row["who"] = user
        self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["verified", "declined", "declined", "verified", "declined", "verified", "verified", "verified"])
        self.assertEqual(db.rows[2]["note"], "your submission 1, with 9 pieces, is not larger: without some of them, it is published for this case too, under your name")
        # The larger one is not valid: it says nothing of the other one.
        db = FakeDatabase(of(9, "2.5", "overlap")[0], of(8, "2.5")[0])
        self.check(db)
        self.assertEqual([r["status"] for r in db.rows.values()], ["rejected", "verified"])
        # The user took the larger one back while it was checked: it will not be published.
        db, examine = FakeDatabase(of(9, "2.5")[0], of(8, "2.5")[0]), check_deposits.examine

        def slow(*args):
            if db.order == [1]:
                db.rows[1]["status"] = "withdrawn"
            return examine(*args)

        with mock.patch.object(check_deposits, "examine", slow):
            self.assertEqual(self.check(db), [COUNTS % (2, 1, 0, 0, 1, 0)])
        self.assertEqual([r["status"] for r in db.rows.values()], ["withdrawn", "verified"])

    def test_one_that_may_need_no_check_waits_for_the_other(self):
        rows = [{"id": i, "who": "u", "family": f, "n": n, "side": "2"} for i, f, n in ((1, "a", 9), (2, "a", 8), (3, "b", 5), (4, "a", 7))]
        queue = check_deposits.Queue(mock.Mock())
        queue.next = list(rows)
        first, second = queue.take(), queue.take()
        self.assertEqual((first["id"], second["id"]), (1, 3))
        queue.done(first, 0, "verified")
        third, fourth = queue.take(), queue.take()
        self.assertEqual([(r["id"], r["given"] and r["given"]["id"]) for r in (third, fourth)], [(2, 1), (4, 1)])
        # Nothing else to do: it is checked at the same time.
        queue = check_deposits.Queue(mock.Mock())
        queue.next = rows[:2]
        self.assertEqual([(r["id"], r["given"]) for r in (queue.take(), queue.take())], [(1, None), (2, None)])

    def test_a_deposit_decided_meanwhile_is_left_alone(self):
        db = FakeDatabase(self.packing("valid"))
        examine = check_deposits.examine

        def slow(*args):
            db.rows[1]["status"] = "withdrawn"
            return examine(*args)

        with mock.patch.object(check_deposits, "examine", slow):
            self.check(db)
        self.assertEqual((db.rows[1]["status"], "report" in db.rows[1]), ("withdrawn", False))

    def test_one_that_its_user_took_back(self):
        db = FakeDatabase(self.packing("valid"), self.packing("valid"))

        def check_read(deposit, read=db.check_read):
            db.rows[1]["status"] = "withdrawn"
            return read(deposit)

        db.check_read = check_read
        self.assertEqual(self.check(db), [COUNTS % (2, 1, 0, 0, 1, 0)])
        self.assertEqual([r["status"] for r in db.rows.values()], ["withdrawn", "verified"])

    def test_a_verifier_that_does_not_start_rejects_nothing(self):
        (self.dir / "packing_verify" / "deposits.py").unlink()
        db = FakeDatabase(self.packing("valid"))
        with self.assertRaisesRegex(RuntimeError, "No module named 'packing_verify.deposits'"):
            self.check(db)
        self.assertEqual((db.rows[1]["status"], db.at_work), ("pending", False))

    def test_a_tool_that_does_not_start_rejects_nothing(self):
        """It puts right contacts that were rounded: without it, these packings would be refused. The site may serve an older one, or a page of error."""
        for code, why in (("raise SystemExit('no option --lines')", "no option --lines"), ("print('<html>')", "no message"), ("pass", "no message")):
            db = FakeDatabase(self.packing("valid"))
            with mock.patch.object(check_deposits, "tightener", return_value=(sys.executable, "-c", code)), self.assertRaisesRegex(RuntimeError, "the tool that tightens packings does not work: " + why):
                self.check(db)
            self.assertEqual((db.rows[1]["status"], db.at_work), ("pending", False))

    def test_the_log_says_nothing_of_a_deposit(self):
        """It is public. The texts of a user, their number, their case and the reasons are not there."""
        hostile = "a\n::stop-commands::x\r##[add-mask]b\u2028::error::c"
        db = FakeDatabase(self.packing(hostile), self.packing("valid"), proof(certificate="no network"), self.packing("crash"), self.packing("valid"))
        db.unwritable = {5}
        self.assertEqual(self.check(db, expected=1), [COUNTS % (5, 1, 2, 0, 0, 2)])

    def test_the_database_knows_when_a_run_begins_and_ends(self):
        for event, scheduled in (("workflow_dispatch", False), ("schedule", True)):
            db = FakeDatabase(self.packing("valid"))
            self.check(db, GITHUB_EVENT_NAME=event)
            self.assertEqual((db.asked[0], db.asked[-1]), (("check_begin", {"scheduled": scheduled}), ("check_end", {})))
        # One of the schedule of GitHub that the database does not need.
        db = FakeDatabase(self.packing("valid"))
        db.begins = False
        self.assertEqual(self.check(db, GITHUB_EVENT_NAME="schedule"), ["The database starts the runs itself: nothing to do."])
        self.assertEqual((db.order, [function for function, _body in db.asked]), ([], ["check_begin", "check_end"]))

    def test_without_the_key(self):
        db = FakeDatabase(self.packing("valid"))
        self.assertEqual(self.check(db, CHECK_KEY=""), ["There is no key: nothing to do."] * 2)
        self.assertEqual(db.asked, [])


class RecordsOnDemand(unittest.TestCase):
    """A clone without the records, as in deposits.yml: git brings those of the families that wait."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        origin = self.root / "origin"
        pairs = {"dominsqu": ("domino", "square"), "squincir": ("square", "circle"), "squinaell": ("square", "any-ellipse"), "squint": ("square", "t-tetromino")}
        for folder in ("dominsqu", "squincir", "squinaell"):  # there is no record of the last family
            (origin / "data" / "records" / folder).mkdir(parents=True)
            (origin / "data" / "records" / folder / "1.json").write_text(folder, encoding="utf-8")
        families = [{"id": name, "piece": piece, "container": container} for name, (piece, container) in pairs.items()]
        (origin / "data" / "families.json").write_text(json.dumps({"families": families}), encoding="utf-8")
        self.git(origin, "init", "--quiet", "--initial-branch=main")
        self.git(origin, "config", "uploadpack.allowFilter", "true")
        self.git(origin, "config", "uploadpack.allowAnySHA1InWant", "true")
        self.git(origin, "add", ".")
        self.git(origin, "-c", "user.name=Ada", "-c", "user.email=ada@example.org", "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "all")
        self.here = self.root / "here"
        self.git(self.root, "clone", "--quiet", "--depth=1", "--filter=blob:none", "--sparse", origin.as_uri(), "here")
        self.git(self.here, "sparse-checkout", "set", "data/certificates", "tools")
        self.addCleanup(mock.patch.stopall)
        mock.patch.object(check_deposits, "ROOT", self.here).start()

    def git(self, folder, *arguments):
        subprocess.run(["git", "-C", str(folder), *arguments], check=True, capture_output=True)

    def there(self):
        return sorted(path.parent.name for path in self.here.glob("data/records/*/1.json"))

    def test_the_families_that_wait(self):
        records = check_deposits.Records()
        for asked, there in (((), []), (("domino square",), ["dominsqu"]), (("domino square", "square t-tetromino", "", "../.. x", "a b c"), ["dominsqu"]),
                             (("square any-ellipse",), ["dominsqu", "squinaell", "squincir"])):  # its best packing may be one in a circle
            records.bring(set(asked))
            self.assertEqual(self.there(), there)
        self.assertEqual((self.here / "data/records/squincir/1.json").read_text(encoding="utf-8"), "squincir")

    def test_when_git_cannot(self):
        """The run stops, and says it: without its record, a packing would be the first one of its case."""
        records = check_deposits.Records()
        (self.root / "origin").rename(self.root / "gone")
        queue = check_deposits.Queue(records)
        with mock.patch.object(check_deposits, "ask", return_value=[{"id": 1, "who": "u", "family": "domino square", "n": 1, "side": "2"}]):
            for _ in range(2):
                with self.assertRaisesRegex(RuntimeError, "git sparse-checkout"):
                    queue.take()
        self.assertEqual((queue.next, queue.begun, records.missing), ([], [], {"dominsqu", "squincir", "squinaell"}))


class Requests(unittest.TestCase):
    def test_a_connection_is_kept(self):
        served, lost = [], []  # the port that each request comes from, and what it says

        class Database(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def do_POST(self):
                body = self.rfile.read(int(self.headers["Content-Length"]))
                if getattr(self, "lost", False):
                    return lost.append(self.path)  # it never answers
                served.append((self.client_address[1], self.path, self.headers["apikey"], json.loads(body)))
                self.send_response(400 if "wrong" in self.path else 200)
                if "small" in self.path:
                    body = gzip.compress(body)
                    self.send_header("Content-Encoding", self.headers["Accept-Encoding"])
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                self.close_connection = "last" in self.path  # without a word
                self.lost = "idle" in self.path

            def log_message(self, *_):
                pass

        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Database) as server:
            threading.Thread(target=server.serve_forever, daemon=True).start()
            env = {"SUPABASE_URL": "http://127.0.0.1:%d/" % server.server_port, "SUPABASE_ANON_KEY": "public", "CHECK_KEY": "secret"}
            with mock.patch.dict(os.environ, env), mock.patch.object(check_deposits, "OPEN", threading.local()):
                self.assertEqual([check_deposits.ask(function, i=i) for i, function in enumerate(("a", "small", "last", "c"))],
                                 [{"i": i, "key": "secret"} for i in range(4)])
                with self.assertRaisesRegex(urllib.error.HTTPError, "400") as wrong:
                    check_deposits.ask("wrong")
                self.assertNotIn("secret", str(wrong.exception) + wrong.exception.url)
                check_deposits.ask("d")
                ports = [port for port, *_ in served]
                self.assertEqual([ports.index(port) for port in ports], [0, 0, 0, 3, 3, 3])
                self.assertEqual(served[0][1:], ("/rest/v1/rpc/a", "public", {"i": 0, "key": "secret"}))
                # One that says nothing for long is not used again.
                check_deposits.ask("idle")
                with mock.patch.object(check_deposits, "IDLE_S", 0):
                    time.sleep(0.05)
                    self.assertEqual(check_deposits.ask("e"), {"key": "secret"})
                self.assertEqual((len({port for port, *_ in served}), lost), (3, []))
                server.shutdown()
                check_deposits.OPEN.one.close()
            server.server_close()
            with mock.patch.dict(os.environ, env), self.assertRaises(OSError):
                check_deposits.ask("a")


class RealVerifier(Checkout):
    """The same with the package of this repository."""

    def setUp(self):
        super().setUp()
        shutil.copytree(ROOT / "packing_verify", self.dir / "packing_verify", ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copytree(ROOT / "lean", self.dir / "lean", ignore=lambda _folder, names: [n for n in names if n != "Definitions.lean"])
        with open(self.dir / "packing_verify" / "certificates.py", "a", encoding="utf-8") as f:
            f.write("\n\ndef check_signature(bundle, workflow=WORKFLOW, owner=True):\n    pass  # what the tests sign is not signed\n")


class Contract(RealVerifier):
    def reports(self, *payloads):
        db = FakeDatabase(*payloads)
        self.check(db)
        for row in db.rows.values():
            self.assertEqual(row["status"], "rejected" if row["report"]["errors"] else "verified")
        return [row["report"] for row in db.rows.values()]

    @mock.patch.object(check_deposits, "beaten", return_value=None)
    def test_outcome_and_comparison_agree(self, _):
        for value, side, on_file, outcome, compared in (
                ("3", "2.9", None, "record", "better than 3"),
                ("3", "3", None, "coordinates", "equal to 3"),
                ("3", "3.0000005", None, "coordinates", "equal to 3"),
                ("3", "3", "3.0000005", "coordinates", "equal to 3"),
                ("3", "3.0000005", "3", "known", "equal to 3"),
                ("2.9+", "2.95", None, "coordinates", "equal to 2.9+"),
                ("2.9+", "3", None, "worse", "worse than 2.9+"),
                ("2*sqrt(2)", "2.8", None, "record", "better than 2*sqrt(2)"),
                ("3", "3.000001", None, "worse", "worse than 3")):
            with self.subTest(value=value, side=side):
                self.write_record(value, on_file and packing(on_file)["certificate"])
                [report] = self.reports(packing(side))
                self.assertEqual((report["errors"], report["outcome"], report["compared"]), ([], outcome, compared))

    def test_what_the_database_refuses_brings_nothing(self):
        for value, on_file, limit in (("3", None, "3.000001000002"), ("3", "3", "2.999999999002"), ("3", "3.0000005", "3.000000500002"),
                                      ("2.95+", None, "2.960000000002"), ("sqrt(8)", None, "2.828428124748")):
            self.write_record(value, on_file and packing(on_file)["certificate"])
            with mock.patch.object(check_deposits, "beaten", return_value=None):
                [report] = self.reports(packing(limit))
            self.assertIn(report["outcome"], ("known", "worse"), value)
            # One that was sent before this record does not take the time of a check.
            db = FakeDatabase(packing(limit), packing(str(Decimal(limit) - Decimal("5e-12"))))
            self.check(db)
            self.assertEqual("%d.%012d" % divmod(int(useless_from(self.record) * 10 ** 12) + 2, 10 ** 12), limit)  # as tools/limits.py
            self.assertEqual([r["status"] for r in db.rows.values()], ["declined", "verified"])

    def test_cases_without_a_record(self):
        two = [{"x": "1", "y": "1/2"}, {"x": "1", "y": "3/2"}]
        in_triangle = dict(CASE, container="triangle", n=2)
        reports = self.reports(
            packing(case=dict(CASE, n=2), certificate={"side": "2", "placements": two}),
            packing(case=in_triangle, certificate={"field": "Q(sqrt3)", "side": "9", "placements": [{"x": "4", "y": "1/2"}, {"x": "4", "y": "3/2"}]}),
            packing(case=dict(CASE, n=3), certificate={"side": "3", "placements": two + [{"x": "1", "y": "5/2"}]}),
            certified(n=2))
        self.assertEqual((reports[0]["errors"], reports[0]["outcome"], reports[0]["compared"]), ([], "first", "no record yet"))
        for report in reports[1:3]:  # valid, but another family, or above n_max
            self.assertEqual((report["errors"], "outcome" in report), (["case: the site does not cover this case"], False))
        self.assertEqual(reports[3]["errors"], ["case: there is no record for this case"])

    def test_proofs(self):
        lean = "Lean proof of 27 bytes, certified on 2026-12-22"
        self.assertEqual(self.reports(certified(), certified("lower_bound", paper=LINK)),
                         [{"errors": [], "notes": [lean, "optimality, record 3"]}, {"errors": [], "notes": [lean, "lower bound 3, record 3"]}])
        without = certified()
        del without["certificate"]
        for report in self.reports(certified("lower_bound", "3.0001"), proof(kind="lower_bound", certificate=certified()["certificate"]), certified(bound="2"), without,
                                   certified(value="29/10"), certified(paper="http://arxiv.org/abs/1"), certified(paper="https://a:b@arxiv.org/"), certified(url=LINK)):
            self.assertEqual((set(report), len(report["errors"])), ({"errors", "notes"}, 1), report)

    def test_hostile_payloads(self):
        def cert(**changes):
            return packing(certificate=dict(packing()["certificate"], **changes))

        cases = [None, [], 1, "x", {"piece": "domino"}, dict(CASE, n="../../../families"), dict(CASE, n=True), dict(CASE, n=1.0),
                 dict(CASE, n=0), dict(CASE, n=10 ** 9), dict(CASE, piece=[]), dict(CASE, container={}), dict(CASE, piece=None)]
        hostile = [None, [], [packing()], 0, 1.5, True, "", "null", {}, {"format": None}, {"format": ["packing-arena-submission-1"]}]
        payloads = [json.dumps(p) for p in hostile + [packing(case=c) for c in cases] + [proof(case=c) for c in cases[:7]]
                    + [packing(certificate=c) for c in (None, [], "x", {})]
                    + [cert(field=[]), cert(side="-" * 1500 + "9"), cert(side="1" + "0" * 400), cert(side=2), cert(placements=[None])]
                    + [certified(paper=[LINK]), certified(paper="https://" + "a" * 100000), dict(certified(), kind={}), proof(kind="lower_bound", bound=[]),
                       proof(kind="lower_bound", bound="1/0"), certified(certificate={}), certified(certificate=[]), {"format": proof()["format"]}]]
        # The database refuses a number above 100000 and what is nested 40 times.
        payloads += ["100000", '{"format": 100000}', "[" * 40 + "]" * 40, json.dumps(certified(paper="NESTED")).replace('"NESTED"', "[" * 39 + "]" * 39)]
        long_sum = cert(side="1" + "+1" * 3 + "+0" * 90)  # hard to read, but valid
        reports = self.reports(*payloads, long_sum, packing(), certified())
        for payload, report in zip(payloads, reports):
            self.assertTrue(report["errors"], payload[:200])
            self.assertTrue(all(isinstance(e, str) and 0 < len(e) <= 330 for e in report["errors"]), report)
        self.assertEqual([r["errors"] for r in reports[-3:]], [[], [], []])


TWO = dict(CASE, n=2)


def two(side, *places, **changes):
    """Two upright dominoes."""
    return packing(case=TWO, certificate={"side": side, "placements": [{"x": x, "y": y, "quarter": 1} for x, y in places]}, **changes)


class Tightened(RealVerifier):
    """The packing of the tool of the site takes the place of what was sent, if the verifier accepts it."""
    SENT = two("2.01", ("0.5", "1"), ("1.505", "1.004"), comment="mine")

    def row(self, better, gains=True, sent=SENT):
        self.tightened.return_value = better and {"payload": better, "gains": gains}
        db = FakeDatabase(sent)
        self.check(db)
        return db.rows[1], db.whole(1)

    def test_a_tighter_packing(self):
        better = two("2", ("1/2", "1"), ("3/2", "1"))
        row, payload = self.row(better)
        self.assertEqual(payload, dict(self.SENT, certificate=better["certificate"]))
        self.assertEqual((row["status"], row["report"]["side"], row["report"]["errors"]), ("verified", "2", []))
        self.assertIn("tightened by the site", row["report"]["notes"])
        # Contacts that were rounded, and pieces that overlap a little.
        row, payload = self.row(better, sent=two("1.99999", ("0.5", "1"), ("1.49999", "1")))
        self.assertEqual((row["status"], payload["certificate"]), ("verified", better["certificate"]))

    def test_the_verifier_has_the_last_word(self):
        for better, gains in ((two("1.9", ("0.5", "1"), ("1.4", "1")), True), (two("2.01", ("0.5", "1"), ("1.505", "1.003")), False), (None, False)):
            row, payload = self.row(better, gains)
            self.assertEqual((row["status"], payload, row["report"]["side"]), ("verified", self.SENT, "2.01"))
            self.assertNotIn("tightened by the site", row["report"]["notes"])
        row, _payload = self.row(two("1.9", ("0.5", "1"), ("1.4", "1")), sent=two("1.9", ("0.5", "1"), ("1.4", "1")))
        self.assertEqual(row["status"], "rejected")

    def program(self, code):
        """What a tool written in Python says, in place of the one of the site."""
        with check_deposits.Tools() as tools:
            tools.tightener.command = (sys.executable, "-c", code)
            return TIGHTENED(tools, b"{}")

    def test_a_tool_that_fails(self):
        self.assertEqual(self.program("print('{\"gains\": true}')"), {"gains": True})
        self.assertIsNone(self.program("print('null')"))
        for code, error, why in (("print('not JSON')", ValueError, ""), ("print('[' * 100000)", RecursionError, ""), ("raise SystemExit(1)", RuntimeError, "stopped: no message"),
                                 ("raise ValueError('at line 3')", RuntimeError, "stopped: ValueError: at line 3")):
            with self.assertRaisesRegex(error, why, msg=code):
                self.program(code)
        with mock.patch.object(check_deposits, "TIGHTEN_LIMIT_S", 0.5), self.assertRaisesRegex(check_deposits.TooLong, "the tightening took longer"):
            self.program("import time; time.sleep(60)")
        # The deposit is not published as it was sent: it stays there, and the run is not a success.
        self.tightened.side_effect = RuntimeError("the tool that tightens packings has stopped")
        db = FakeDatabase(self.SENT)
        self.check(db, 1)
        self.assertEqual(db.rows[1]["status"], "pending")

    def test_the_programs_do_not_get_the_keys(self):
        names = {"SUPABASE_URL": "u", "SUPABASE_ANON_KEY": "k", "CHECK_KEY": "secret", "GH_TOKEN": "t", "A_PLAIN_VARIABLE": "1"}
        with mock.patch.dict(os.environ, names):
            tools = check_deposits.Tools()
        self.assertEqual([sorted(set(names) & set(child.env)) for child in (tools.verifier, tools.tightener)], [["A_PLAIN_VARIABLE", "GH_TOKEN"], ["A_PLAIN_VARIABLE"]])


class Limits(RealVerifier):
    def test_what_the_database_gets(self):
        shutil.copy(ROOT / "tools" / "limits.py", self.dir / "tools")
        filled = dict(self.record, case=TWO, best={"value": "2", "fills": True, "sources": [], "proved": {"name": "area"}})
        (self.data / "records" / "dominsqu" / "2.json").write_text(json.dumps(filled), encoding="utf-8")
        # Only a lower bound: nothing to refuse.
        (self.data / "records" / "dominsqu" / "3.json").write_text(json.dumps({"case": dict(CASE, n=3)}), encoding="utf-8")
        r = subprocess.run([sys.executable, str(self.dir / "tools" / "limits.py")], capture_output=True, check=True)
        known = json.loads(r.stdout)
        [[piece, container, cases]] = known["limits"]
        self.assertEqual((piece, container, cases["1"]), ("domino", "square", ["3.000001000002", "3", False]))
        self.assertEqual({n: case[1:] for n, case in cases.items()}, {"1": ["3", False], "2": ["2", True]})
        self.assertIn("Bob", known["names"])


class Workflows(unittest.TestCase):
    """What could give a key of this repository to somebody else, or a deposit to the public."""

    def test_the_keys_are_for_the_steps_that_need_them(self):
        using = {"deposits.yml": ["See what waits", "Check what waits", "Say that it is over"], "publish.yml": ["Put the valid deposits in the records", "Publish them", "Tell the depositors, and have the site built",
                                                             "Tell the database that nothing is published"]}
        for path in (ROOT / ".github" / "workflows").glob("*.yml"):
            text = path.read_text(encoding="utf-8")
            # They run with the secrets on files that anybody proposes.
            self.assertNotRegex(text, r"(?m)^  (pull_request_target|workflow_run|issue_comment):", path.name)
            self.assertNotRegex(text, r"secrets: inherit|toJSON\(secrets\)|\bset -x\b", path.name)
            if path.name not in using:
                self.assertNotIn("secrets.", text, path.name)
                continue
            self.assertEqual(set(re.findall(r"secrets\.(\w+)", text)), {"CHECK_KEY", "R2_BUCKET", "R2_KEY", "R2_SECRET"})
            self.assertNotIn("upload-artifact", text)
            self.assertNotIn("actions/cache", text)
            self.assertRegex(text, r"(?m)^permissions:\n  contents: read\n\n")
            self.assertRegex(text, r"(?m)^  workflow_dispatch:\n\n")  # the database starts it, without any input
            self.assertRegex(text, r"(?m)^    if: github\.repository == 'Darkstorme697/PackingArena-Verify' && github\.ref == 'refs/heads/main'$")
            self.assertRegex(text, r"(?m)^  GIT_HTTP_LOW_SPEED_LIMIT: 1000\n  GIT_HTTP_LOW_SPEED_TIME: 300$")  # for the whole run
            head, *steps = re.split(r"(?m)^      - ", text)
            self.assertNotRegex(head, r"secrets\.|github\.token")
            self.assertEqual([re.match("name: (.*)", step)[1] for step in steps if re.search(r"secrets\.|github\.token", step)], using[path.name])
            for step in steps:  # nothing is written in a script by GitHub
                self.assertNotIn("${{", re.split(r"(?m)^  \w+:$", step.partition("run:")[2])[0])  # then comes another job
            # Only what is published writes here, and not in the step that reads the texts of users.
            self.assertEqual(re.findall(r"(?m)^ *(.*): write$", text), ["contents"] if path.name == "publish.yml" else [])
            self.assertEqual(text.count("persist-credentials: false"), text.count("actions/checkout@"))
            if path.name == "publish.yml":
                self.assertEqual([step.split("\n")[0] for step in steps if "github.token" in step], ["name: Publish them"])
                self.assertEqual([step.split("\n")[0][6:] for step in steps if "secrets.R2_" in step], using[path.name][::2])

    def test_each_job_has_the_files_that_it_needs(self):
        """check_deposits.py needs packing_verify, also to count what waits. The check looks for the packings in rows, and
        writes the statements of the proofs: without the first ones, there would be no record."""
        text = (ROOT / ".github" / "workflows" / "deposits.yml").read_text(encoding="utf-8")
        jobs = [set(re.findall(r"(?m)^ {12}(\S+)$", job)) for job in text.split("sparse-checkout: |")[1:]]
        self.assertEqual([{"packing_verify", "tools"} <= job for job in jobs], [True] * text.count("actions/checkout@"))
        self.assertEqual([{"data/rows", "lean"} <= job for job in jobs], [False, True, False])


if __name__ == "__main__":
    unittest.main()
