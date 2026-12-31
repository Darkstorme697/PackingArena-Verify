"""tools/publish_deposits.py: from the deposits that are valid to the records, against a database that the tests make up."""
import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "tests")]

import check_deposits  # noqa: E402
import publish_deposits  # noqa: E402
from test_check_deposits import CASE, FakeDatabase, RealVerifier, certified, packing  # noqa: E402

NAMES = ("name already credited: ", "new name not published: ")


class Site(FakeDatabase):
    """The functions publish_... as well (tests/database.test.ts of the site). Its users are "u", who is Ada, and those of `names`."""

    def __init__(self, *payloads, status="pending"):
        super().__init__(*payloads)
        self.names, self.limits, self.credited, self.ended = {}, None, None, None
        self.confirmed = {}  # the names that the owner has confirmed, by user
        self.named = []  # how many packings had a new name, each time
        self.publishes = self.builds = True
        self.at_once, self.chosen = 10000, []
        for row in self.rows.values():
            row.update(status=status, created_at="2026-12-21T20:53:00+00:00", note=None, confirmed_name=None, ai=False, published_ai=False)

    def name_of(self, row):
        return self.names.get(row["who"], "Ada")

    @staticmethod
    def is_proof(row):
        return json.loads(row["payload"]).get("format") == "packing-arena-contribution-1"

    def theirs(self, who, name):
        known = name in self.confirmed.get(who, []) or any(r["who"] == who and r["confirmed_name"] == name and not self.is_proof(r) for r in self.rows.values())
        return [name] if known else []

    def publish_begin(self, scheduled):
        self.asked_by_schedule = scheduled
        self.chosen = [r["id"] for r in self.rows.values() if r["status"] == "verified" and r["note"] is None][:self.at_once]
        return self.publishes

    def publish_next(self, after):
        def of(r):
            name = None if self.is_proof(r) else self.name_of(r)
            return {"id": r["id"], "who": r["who"], "created_at": r["created_at"], "payload": json.loads(r["payload"]), "name": name,
                    "names": self.theirs(r["who"], name) if name else [r["confirmed_name"]] if r["confirmed_name"] else [], "ai": r["ai"]}
        return [of(r) for r in self.rows.values() if r["id"] in self.chosen and r["status"] == "verified" and r["note"] is None and r["id"] > after][:2]

    def publish_write(self, deposit, result, note, name, ai, certificate=None):
        if deposit in self.unwritable:
            raise urllib.error.HTTPError("publish_write", 400, "Bad Request", {}, None)
        row = self.rows[deposit]
        if row["status"] != "verified":
            return
        if (result != "held" or certificate) and not self.is_proof(row):
            self.gone.add(deposit)
        if result == "held":
            if certificate:
                row["payload"] = json.dumps(dict(json.loads(row["payload"]), certificate=certificate))
            if name is None or not note.startswith(NAMES[0]) or name == self.name_of(row):
                row["note"] = note
            return
        row.update(status=result, note=note if result == "declined" else None)
        if result == "approved" and name:
            row.update(confirmed_name=name, published_ai=ai)

    def publish_names(self):
        published = {}
        for r in self.rows.values():
            if r["status"] == "approved" and not self.is_proof(r):
                published.setdefault(r["who"], []).append(r)
        queue = []
        for who, rows in published.items():
            name = self.name_of(rows[0])
            changed = [{"id": r["id"], "ai": r["ai"]} for r in rows if r["confirmed_name"] != name or r["ai"] != r["published_ai"]]
            if changed and not any((r["note"] or "").startswith(NAMES) for r in rows):
                queue.append({"who": who, "name": name, "names": self.theirs(who, name), "deposits": changed})
        return queue

    def publish_name(self, name, deposits, kept=None):
        rows = [self.rows[d["id"]] for d in deposits]
        if rows[0]["who"] in self.unwritable:
            raise urllib.error.HTTPError("publish_name", 500, "canceling statement due to statement timeout", {}, None)
        if kept:
            if self.name_of(rows[-1]) == name:
                rows[-1]["note"] = kept
            return
        self.named.append(len(deposits))
        for row, d in zip(rows, deposits):
            row.update(confirmed_name=name, published_ai=d["ai"])

    def publish_limits(self, limits, names):
        self.limits, self.credited = limits, names

    def publish_end(self, behind, failures):
        self.ended = (behind, list(failures))
        return behind and self.builds


class Publish(RealVerifier):
    """The two steps of the job, with the programs of this repository."""

    def setUp(self):
        super().setUp()
        shutil.copytree(ROOT / "tools", self.dir / "tools", ignore=shutil.ignore_patterns("__pycache__"), dirs_exist_ok=True)
        mock.patch.object(publish_deposits, "ROOT", self.dir).start()
        self.behind = mock.patch.object(publish_deposits, "behind", return_value=True).start()
        publish_deposits.problems.clear()

    def step(self, db, *argv, **more):
        out = self.dir / "output"
        out.write_text("")
        env = {"SUPABASE_URL": "https://x.invalid", "SUPABASE_ANON_KEY": "k", "CHECK_KEY": "secret", "GITHUB_OUTPUT": str(out), **more}
        with db.patched(), mock.patch.dict(os.environ, env), contextlib.redirect_stdout(io.StringIO()) as log:
            status = publish_deposits.main(argv)
        return status, log.getvalue(), dict(line.split("=") for line in out.read_text().splitlines())

    def publish(self, db, meanwhile=lambda: None, expected=0):
        """How many are left to the owner."""
        file, before = str(self.dir / "decisions.json"), [dict(row) for row in db.rows.values()]
        status, log, said = self.step(db, "prepare", file)
        self.assertEqual((status, said["run"], list(db.rows.values())), (0, "true", before))  # nothing is said before the push
        publish_deposits.problems.clear()  # the other step is another program
        meanwhile()
        self.exit_status, more, built = self.step(db, "settle", file)
        self.assertEqual((self.exit_status, built), (expected, {"build": "true" if db.ended[0] and db.builds else "false"}), log + more)
        self.log, self.problems = log + more, db.ended[1]
        publish_deposits.problems.clear()
        return int(said["held"])

    def states(self, db):
        return [(row["status"], row["note"]) for row in db.rows.values()]

    def on_file(self):
        return json.loads(self.record_file.read_text(encoding="utf-8"))


# Not smaller than the packings of one domino of these tests, which would come from it.
TWO = {"side": "5/2", "placements": [{"x": "1", "y": "1/2"}, {"x": "1", "y": "3/2"}]}


class Stored(Publish):
    """The coordinates of the packings, from the storage to the records or to the owner."""

    def site(self, *payloads):
        """After their check."""
        db = Site(*payloads)
        self.check(db)
        self.assertEqual({r["status"] for r in db.rows.values()}, {"verified"})
        return db

    def test_from_the_storage_to_the_records(self):
        db = self.site(packing("2"), packing(case=dict(CASE, n=2), certificate=TWO))
        self.assertEqual((sorted(db.files), "placements" in db.rows[1]["payload"]), ([1, 2], False))
        self.assertEqual(self.publish(db), 0)
        self.assertEqual([state for state, _ in self.states(db)], ["approved", "approved"])
        self.assertEqual(self.on_file()["best"]["certificate"]["placements"], packing()["certificate"]["placements"])
        self.assertEqual(db.files, {})

    def test_nothing_is_erased_before_the_push(self):
        db = self.site(packing("2"))
        self.step(db, "prepare", str(self.dir / "decisions.json"))
        self.assertEqual(sorted(db.files), [1])

    def test_one_that_is_left_to_the_owner(self):
        db = self.site(packing("2"))
        db.names["u"] = "Bob"  # who has the record already
        self.assertEqual(self.publish(db), 1)
        self.assertEqual((db.rows[1]["status"], db.files), ("verified", {}))
        self.assertRegex(db.rows[1]["note"], "^name already credited: ")
        self.assertEqual(json.loads(db.rows[1]["payload"]), packing("2"))
        db.confirmed["u"], db.rows[1]["note"] = ["Bob"], None  # the owner has confirmed the name
        self.assertEqual(self.publish(db), 0)
        self.assertEqual(db.rows[1]["status"], "approved")

    def test_a_storage_that_does_not_answer(self):
        """The first one that cannot be read waits, with all that came after it."""
        db = self.site(packing("5/2"), packing(case=dict(CASE, n=2), certificate=TWO), packing("2"))
        db.unstored = {2}
        self.assertEqual(self.publish(db, expected=1), 0)
        self.assertEqual([state for state, _ in self.states(db)], ["approved", "verified", "verified"])
        self.assertEqual((self.on_file()["best"]["value"], self.problems), ("5/2", ["deposit 2: the storage does not answer, HTTPError: HTTP Error 503: Service Unavailable"]))
        db.unstored = set()
        self.assertEqual(self.publish(db), 0)
        self.assertEqual(([state for state, _ in self.states(db)], db.files), (["approved"] * 3, {}))

    def test_coordinates_that_are_not_those_found_valid(self):
        for change in (lambda db: db.files.clear(), lambda db: db.files[1].update(side="1"), lambda db: db.files.update({1: {}})):
            db = self.site(packing("2"))
            change(db)
            self.assertEqual(self.publish(db), 1)
            self.assertEqual((self.on_file()["best"]["value"], db.rows[1]["status"], db.rows[1]["note"]), ("3", "verified", publish_deposits.NOT_BY_ITSELF))
            self.assertEqual(self.problems, ["deposit 1: its coordinates are not in the storage"])

    def test_a_file_that_cannot_be_erased(self):
        db = self.site(packing("2"))
        self.publish(db, meanwhile=lambda: db.unstored.add(1), expected=1)
        self.assertEqual((db.rows[1]["status"], self.problems),
                         ("approved", ["the storage does not answer, HTTPError: HTTP Error 503: Service Unavailable"]))
        self.assertEqual((db.gone, list(db.files)), ({1}, [1]))  # for the next run


class OneByOne(Publish):
    """add_deposit.py is replaced: the comment of a deposit says what happens."""

    def setUp(self):
        super().setUp()
        (self.dir / "tools" / "limits.py").write_text("print('{\"limits\": [[1]], \"names\": [\"Zo\\u00e9\"]}')", encoding="utf-8")
        (self.dir / "tools" / "add_deposit.py").write_text(
            "import json, os, sys, time\n"
            "given = json.load(open(sys.argv[1], encoding='utf-8'))\n"
            "many = isinstance(given, list)\n"
            "with open(__file__ + '.calls', 'a') as f: f.write('%d ' % (len(given) if many else 1))\n"
            "said, held = [], []\n"
            "for one in given if many else [given]:\n"
            "    what = one['payload']['comment']\n"
            "    if what == 'keys': what = '1 keys: %d' % sum(k.startswith(('SUPABASE', 'GITHUB', 'CHECK')) for k in os.environ)\n"
            "    if what == 'crash': raise TypeError('crash of ' + one['display_name'])\n"
            "    if what == 'long': print('7 s: records read', file=sys.stderr, flush=True); time.sleep(9)\n"
            "    if what == 'seconds': what = '1 seconds: ' + ' '.join(sys.argv[2:])\n"
            "    if one['payload']['case'] in held: what = '4 an earlier one waits'\n"
            "    if what[0] == '4': held.append(one['payload']['case'])\n"
            "    said.append([int(what[0]), 'nothing changed: ' + what[2:]])\n"
            "print(json.dumps(said) if many else said[0][1]); sys.exit(0 if many else said[0][0])\n", encoding="utf-8")

    def calls(self):
        """How many deposits went to the tool, each time."""
        return (self.dir / "tools" / "add_deposit.py.calls").read_text().split()

    def database(self, *comments):
        return Site(*(packing(comment=c) for c in comments), status="verified")

    def test_what_becomes_of_a_deposit(self):
        db = self.database("0 fine", "1 worse", "3 strange", "crash", "keys", "1 ::error::x\nsecond", "4 no network")
        self.assertEqual(self.publish(db), 2)
        self.assertEqual(self.states(db), [("approved", None), ("declined", "worse"), ("verified", "strange"), ("verified", publish_deposits.NOT_BY_ITSELF),
                                           ("declined", "keys: 0"), ("declined", "::error::x\nsecond"), ("verified", None)])
        self.assertEqual(self.calls(), ["7", "3", "4", "2", "1", "1", "2"])  # the fourth one crashes: it ends alone
        # The log is public: numbers, and nothing else. What went wrong goes to the database.
        self.assertEqual(self.log, "6 valid deposits or names: 1 published, 3 that bring nothing, 2 left to the owner\n")
        self.assertEqual(self.problems, ["%s: TypeError: crash of Ada" % what for what in ("7 deposits together", "4 deposits together", "2 deposits together", "deposit 4")])
        # The next run handles only what no program has judged yet.
        self.assertEqual(self.publish(db), 0)
        self.assertEqual((self.log, self.problems), ("0 valid deposits or names: 0 published, 0 that bring nothing, 0 left to the owner\n", []))

    def test_what_cannot_be_written_does_not_stop_the_rest(self):
        (self.dir / "tools" / "change_name.py").write_text("print('0 record(s) changed')")
        db = self.database(*["0 fine"] * 30)
        for i in range(4, 31):
            db.rows[i].update(who="v", status="approved", confirmed_name="Bob")
        # One write fails, and so does the new name of a user with many packings.
        db.names["v"], db.unwritable = "Carol", {2, "v"}
        self.publish(db, expected=1)
        self.assertEqual((self.states(db)[:3], db.rows[4]["confirmed_name"]), ([("approved", None), ("verified", None), ("approved", None)], "Bob"))
        self.assertEqual(self.problems, ["deposit 2 could not be written, HTTPError: HTTP Error 400: Bad Request",
                                         "deposit 30 could not be written, HTTPError: HTTP Error 500: canceling statement due to statement timeout"])
        self.assertEqual(self.log.splitlines()[1:], ["Something could not be written in the database, which says what."])
        self.assertIsNotNone(db.limits)
        # The next run writes them, not all at once.
        db.unwritable = set()
        self.publish(db)
        self.assertEqual((self.states(db), db.publish_names(), db.named), ([("approved", None)] * 30, [], [10, 10, 7]))
        # And then only what changes.
        db.rows[5]["ai"], db.named = True, []
        self.publish(db)
        self.assertEqual((db.rows[5]["published_ai"], db.publish_names(), db.named), (True, [], [1]))

    def test_all_that_wait_in_one_run(self):
        db = self.database(*["0 fine"] * 5)
        self.publish(db)
        self.assertEqual((self.states(db), self.calls()), ([("approved", None)] * 5, ["5"]))
        # Too many: the rest is for the next run.
        db = self.database(*["0 fine"] * 5)
        db.at_once = 3
        self.publish(db)
        self.assertEqual(self.states(db), [("approved", None)] * 3 + [("verified", None)] * 2)
        # Not before an earlier one, about the same case, that has to be tried again.
        db = self.database("4 no network", "0 fine", "0 fine")
        db.rows[3]["payload"] = json.dumps(packing(comment="0 fine", case=dict(CASE, n=2)))
        self.publish(db)
        self.assertEqual(self.states(db), [("verified", None), ("verified", None), ("approved", None)])
        # Too long: as well.
        db = self.database("0 fine")
        with mock.patch.object(publish_deposits, "RUN_TIME_S", -1):
            self.publish(db)
        self.assertEqual(self.states(db), [("verified", None)])

    def test_the_time_that_is_left(self):
        db = self.database("seconds", "0 fine")
        self.publish(db)
        option, seconds = db.rows[1]["note"].removeprefix("seconds: ").split()
        self.assertEqual(option, "--seconds")
        self.assertTrue(0 < float(seconds) <= publish_deposits.RUN_TIME_S / 2, seconds)

    def test_a_run_that_is_too_long_says_where_it_was(self):
        db = self.database("long", "0 fine")
        with mock.patch.multiple(publish_deposits, RUN_TIME_S=1, TIME_LIMIT_S=1):
            self.publish(db)
        self.assertEqual((self.states(db), self.calls()), ([("verified", None)] * 2, ["2"]))
        self.assertEqual(self.problems, ["2 deposits together: stopped after 2 s. Last message: 7 s: records read"])

    def test_a_deposit_withdrawn_meanwhile_is_left_alone(self):
        db = self.database("0 fine")
        self.publish(db, lambda: db.rows[1].update(status="withdrawn"))
        self.assertEqual(self.states(db), [("withdrawn", None)])

    def test_the_limits_and_the_names(self):
        """At each run, even without a deposit: the owner may have changed a record by hand."""
        db = self.database()
        self.publish(db)
        self.assertEqual((db.limits, db.credited), ([[1]], ["Zo\u00e9"]))
        # They stop nothing else.
        (self.dir / "tools" / "limits.py").write_text("raise ValueError('no value')", encoding="utf-8")
        db = self.database("0 fine", "3 strange")
        self.assertEqual(self.publish(db, expected=1), 1)
        self.assertEqual((self.states(db), self.problems), ([("approved", None), ("verified", "strange")], ["the limits were not sent, RuntimeError: ValueError: no value"]))

    def test_the_site_is_built_when_it_is_behind(self):
        db = self.database("0 fine")
        self.behind.return_value = False
        self.publish(db)
        self.assertEqual(db.ended, (False, []))
        # Also when an earlier build has failed, without a new deposit.
        self.behind.return_value = True
        self.publish(db)
        self.assertEqual(db.ended, (True, []))
        # The database could not call the host: the owner has to know.
        db.builds = False
        self.publish(db, expected=1)
        self.assertIn("the database has not asked for a build", self.log)

    def test_a_run_that_has_nothing_to_do(self):
        db = self.database("0 fine")
        self.assertEqual(self.step(db, "prepare", "x", CHECK_KEY=""), (0, "There is no key: nothing to do.\n", {}))
        self.assertEqual(db.asked, [])
        db.publishes = False
        self.assertEqual(self.step(db, "prepare", "x", GITHUB_EVENT_NAME="schedule"), (0, "The database starts the runs itself: nothing to do.\n", {}))
        self.assertEqual(db.asked, [("publish_begin", {"scheduled": True})])
        self.step(db, "prepare", "x", GITHUB_EVENT_NAME="workflow_dispatch")
        self.assertEqual(db.asked[1:], [("publish_begin", {"scheduled": False})])

    def test_a_crash_says_nothing_of_a_deposit(self):
        """Not in the log; the database knows, when it answers, and the run is over."""
        db = self.database("0 fine")
        file = str(self.dir / "decisions.json")
        with mock.patch.object(publish_deposits, "add", side_effect=ValueError("the name of Ada")):
            status, log, said = self.step(db, "prepare", file)
            self.assertEqual((status, said, db.ended), (1, {}, (False, ["prepare: ValueError: the name of Ada"])))
            self.assertRegex(log, r"^ValueError, line \d+, \d+, \d+\n$")
            db.publish_end = None
            self.assertRegex(self.step(db, "prepare", file)[1], r"^ValueError, line .*\nThe database was not told: TypeError\n$")
        self.assertEqual(self.states(db), [("verified", None)])

    def test_records_that_are_not_pushed(self):
        db, file, why = self.database("0 fine", "crash"), str(self.dir / "decisions.json"), self.dir / "said.txt"
        self.step(db, "prepare", file)
        before = list(publish_deposits.problems)
        for text, said in ((None, "the records could not be pushed"), ("FAIL  data\n      what is wrong\n1 invalid\n", "FAIL data | what is wrong | 1 invalid")):
            if text:
                why.write_text(text, encoding="utf-8")
            publish_deposits.problems.clear()
            self.assertEqual(self.step(db, "stop", file, str(why)), (0, "", {}))
            self.assertEqual(db.ended, (False, ["nothing was published: " + said, *before]))
        self.assertEqual(self.states(db), [("verified", None)] * 2)

    def test_a_program_that_hangs(self):
        db = self.database("0 fine")
        with mock.patch.object(publish_deposits, "TIME_LIMIT_S", 0):
            self.assertEqual(self.publish(db), 1)
        self.assertEqual(self.states(db), [("verified", publish_deposits.NOT_BY_ITSELF)])


class FromDepositToRecord(Publish):
    """The check, then the publication."""

    def test_deposits_of_a_day(self):
        two = [{"x": "1", "y": "1/2"}, {"x": "1", "y": "3/2"}]
        db = Site(packing("2.5"), packing("2"), packing("2"), packing("2.2"), certified(value="2"), packing("1.9"),
                  packing(case=dict(CASE, n=2), certificate={"side": "2", "placements": two}), certified("lower_bound", "3/2"), certified("lower_bound", "sqrt(2)"))
        with mock.patch.object(check_deposits, "gives", return_value=False):  # none is declined before its check
            self.check(db)
        self.assertEqual(self.publish(db), 0)
        self.assertEqual(self.states(db), [
            ("approved", None), ("approved", None), ("declined", "same value as 2, whose coordinates are on file"), ("declined", "worse than 2"),
            ("rejected", None), ("rejected", None), ("approved", None), ("approved", None),
            ("declined", "no proof is needed: the areas alone give the bound 1.41421356, and sqrt(2) is not greater by more than 0.000001")])
        # The name of a packing is kept, and the one of a proof is not the one of its depositor.
        self.assertEqual([db.rows[i]["confirmed_name"] for i in (1, 2, 3, 7, 8)], ["Ada", "Ada", None, "Ada", None])
        # From now on, the database refuses at once what does not beat these records.
        self.assertEqual(sorted(db.limits), [["domino", "square", {"1": ["1.999999999002", "2", False], "2": ["1.999999999002", "2", True]}]])
        self.assertLess({"Ada", "ada-l"}, set(db.credited))
        record = self.on_file()
        best = record["best"]
        self.assertEqual((best["value"], best["found"]["name"], best["sources"][0]["id"]), ("2", "Ada", "deposit-2"))
        self.assertTrue(self.record_file.with_name("2.json").is_file())
        self.assertEqual(record["credits"]["lower_bound"]["name"], "ada-l")

    def test_the_name_of_somebody_else(self):
        def two(side):
            return packing(case=dict(CASE, n=2), certificate={"side": side, "placements": [{"x": "1", "y": "1/2"}, {"x": "1", "y": "3/2"}]})

        record = self.on_file()
        record["credits"]["lower_bound"] = {"name": "Bob", "sources": [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}], "value": "1.45"}
        self.record_file.write_text(json.dumps(record), encoding="utf-8")
        db = Site(packing("2.5"), packing("2.4"), packing("2.3"), two("2.2"), certified("lower_bound", "3/2", owner="Bob"), status="verified")
        for i, who in ((2, "v"), (3, "w"), (4, "v"), (5, "w")):  # 1 is of Ada, whom nobody knows yet
            db.rows[i]["who"] = who
        db.names.update(v="BOB", w="Ada")
        self.assertEqual(self.publish(db), 4)
        self.assertEqual([status for status, _note in self.states(db)], ["approved"] + ["verified"] * 4)
        for i, name in ((2, "BOB"), (3, "Ada"), (4, "BOB"), (5, "Bob")):
            self.assertTrue(db.rows[i]["note"].startswith("name already credited: %s. If it is yours, " % name), db.rows[i]["note"])
            self.assertLess(len(db.rows[i]["note"]), 400)
        # The owner knows them: this user keeps the name, and the proof is another matter.
        db.confirmed["v"] = ["BOB"]
        db.rows[5]["confirmed_name"] = "Bob"
        for i in (2, 4, 5):
            db.rows[i]["note"] = None
        self.assertEqual(self.publish(db), 0)
        self.assertEqual([status for status, _note in self.states(db)], ["approved", "approved", "verified", "approved", "approved"])
        # Whoever sent the proof of Bob is not Bob.
        db.names["w"] = "Bob"
        db.rows[3].update(note=None, payload=json.dumps(packing("2")))
        self.assertEqual(self.publish(db), 1)

    def record_of_zoe(self):
        """The name of somebody else, on another case."""
        record = self.on_file()
        record["case"], record["best"]["found"]["name"] = dict(CASE, n=2), "Zoe"
        self.record_file.with_name("2.json").write_text(json.dumps(record), encoding="utf-8")

    def credited(self):
        return self.on_file()["best"]["found"]["name"]

    def test_a_name_taken_between_two_steps(self):
        self.record_of_zoe()
        db = Site(packing("2.5"), status="verified")
        self.publish(db, lambda: db.names.update(u="Carol"))
        self.assertEqual((self.credited(), db.rows[1]["confirmed_name"]), ("Ada", "Ada"))
        # The next run gives it to the packing, which may have a bad note about the name before.
        self.publish(db, lambda: db.names.update(u="Dan"))
        self.assertEqual((self.credited(), db.rows[1]["confirmed_name"]), ("Carol", "Carol"))
        db.names["u"] = "Zoe"
        self.assertEqual(self.publish(db, lambda: db.names.update(u="Dan")), 1)
        self.assertEqual(self.states(db), [("approved", None)])
        self.publish(db)
        self.assertEqual((self.credited(), db.rows[1]["confirmed_name"]), ("Dan", "Dan"))
        # The same for a deposit that is not published yet.
        self.write_record("3")
        db = Site(packing("2.1"), status="verified")
        db.names["u"] = "Zoe"
        self.publish(db, lambda: db.names.update(u="Eve"))
        self.assertEqual(self.states(db), [("verified", None)])

    def test_a_new_name_is_put_on_what_is_published(self):
        self.record_of_zoe()
        db = Site(packing("2.5"), packing("2.4"), certified("lower_bound", "3/2"), packing("2.3"), status="verified")
        db.rows[4]["status"] = "pending"
        self.publish(db)
        db.names["u"] = "Carol"
        # The fourth one arrives with the new name, which the records have only because of the first ones.
        db.rows[4]["status"] = "verified"
        self.assertEqual(self.publish(db), 0)
        self.assertEqual(self.credited(), "Carol")
        self.assertEqual([r["confirmed_name"] for r in db.rows.values()], ["Carol", "Carol", None, "Carol"])
        self.assertEqual(db.publish_names(), [])
        # The name of somebody else: the records keep the old one, until the owner knows that it is the same person.
        db.names["u"] = "Zoe"
        self.assertEqual(self.publish(db), 1)
        self.assertEqual((self.credited(), db.rows[4]["confirmed_name"]), ("Carol", "Carol"))
        self.assertEqual([r["note"] is None for r in db.rows.values()], [True, True, True, False])
        self.assertTrue(db.rows[4]["note"].startswith("name already credited: Zoe. If it is yours, "))
        self.assertEqual(self.publish(db), 0)  # it is not asked twice
        db.confirmed["u"] = ["Zoe"]
        db.rows[4]["note"] = None
        self.assertEqual(self.publish(db), 0)
        self.assertEqual((self.credited(), self.states(db)), ("Zoe", [("approved", None)] * 4))
        # A tool that fails: the owner looks at it, and the rest goes on.
        db.names["u"] = "Dan"
        (self.dir / "tools" / "change_name.py").write_text("raise TypeError('crash')")
        self.assertEqual(self.publish(db), 1)
        self.assertEqual((db.rows[4]["note"], db.rows[4]["confirmed_name"]), (publish_deposits.NAME_KEPT + publish_deposits.NOT_BY_ITSELF, "Zoe"))
        self.assertEqual(self.problems, ["name of the account of deposit 4: TypeError: crash"])

    def test_what_the_author_says_of_ai(self):
        def found():
            return self.on_file()["best"]["found"]

        db = Site(packing("2.5"), packing("2.4"), status="verified")
        db.rows[2]["ai"] = True
        # Changed while it is published: the next run changes the record.
        self.publish(db, lambda: db.rows[2].update(ai=False))
        self.assertEqual((found(), db.publish_names() == []), ({"name": "Ada", "date": "2026-12-21", "ai": True}, False))
        self.publish(db)
        self.assertEqual((found(), db.publish_names()), ({"name": "Ada", "date": "2026-12-21"}, []))
        # On a packing that is no record any more, and with another name at the same time.
        for i, name in ((1, "Ada"), (2, "Carol")):
            db.rows[i]["ai"], db.names["u"] = True, name
            self.assertEqual(self.publish(db), 0)
            self.assertEqual((found()["name"], found().get("ai"), db.publish_names()), (name, True if i == 2 else None, []))
        self.assertEqual(self.states(db), [("approved", None)] * 2)

    def test_a_run_that_stopped_after_its_push(self):
        db = Site(packing("2"), status="verified")
        self.publish(db)
        published = self.record_file.read_bytes()
        db.rows[1].update(status="verified", confirmed_name=None)
        db.files[1] = packing("2")["certificate"]
        self.publish(db)
        # The name may have changed since: it is not the one of the record.
        self.assertEqual((self.states(db), self.record_file.read_bytes(), db.rows[1]["confirmed_name"]), ([("approved", None)], published, None))
        # Nor does it make this name that of somebody else, for the next packing of the same user.
        two = {"side": "2", "placements": [{"x": "1", "y": "1/2"}, {"x": "1", "y": "3/2"}]}
        db = Site(packing("2"), packing(case=dict(CASE, n=2), certificate=two), status="verified")
        self.publish(db)
        self.assertEqual(self.states(db), [("approved", None)] * 2)

    def test_better_than_a_proved_value(self):
        record = self.on_file()
        record["best"]["proved"] = {"name": "Eve", "sources": [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}]}
        self.record_file.write_text(json.dumps(record), encoding="utf-8")
        before = self.record_file.read_bytes()
        db = Site(packing("2"), status="verified")
        self.assertEqual(self.publish(db), 1)
        self.assertEqual(self.states(db), [("verified", "better than 3, proved optimal by Eve: one of the two is wrong")])
        self.assertEqual(self.record_file.read_bytes(), before)


class TheSite(unittest.TestCase):
    """Which records it has: against a repository on this disk."""

    def git(self, where, *arguments):
        r = subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x@example.org", "-c", "protocol.file.allow=always", "-C", str(where), *arguments], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout.strip()

    def commit(self, where, name, text):
        (where / name).parent.mkdir(exist_ok=True)
        (where / name).write_text(text)
        self.git(where, "add", ".")
        self.git(where, "commit", "-q", "-m", text)
        return self.git(where, "rev-parse", "HEAD")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(tmp.cleanup)
        self.origin, self.here = Path(tmp.name, "origin"), Path(tmp.name, "here")
        self.origin.mkdir()
        self.git(self.origin, "init", "-q", "-b", "main")
        self.git(self.origin, "config", "uploadpack.allowAnySHA1InWant", "true")  # as GitHub
        self.git(self.origin, "config", "receive.denyCurrentBranch", "ignore")

    def test_which_records_the_site_has(self):
        said = {}

        def open_(page, timeout):
            self.assertRegex(page.full_url, r"^https://packingarena\.pages\.dev/data/commit\.txt\?at=\d+$")
            self.assertRegex(page.get_header("User-agent"), "^PackingArena")  # the site answers 403 to the one of urllib
            if isinstance(said["now"], Exception):
                raise said["now"]
            return io.BytesIO(said["now"].encode())

        old = self.commit(self.origin, "data/1", "one")
        same = self.commit(self.origin, "tools", "only a tool")
        records = self.commit(self.origin, "data/1", "two")
        self.git(self.origin.parent, "clone", "-q", "--depth=1", self.origin.as_uri(), str(self.here))  # as on GitHub
        with mock.patch.object(publish_deposits, "ROOT", self.here), mock.patch.object(publish_deposits.urllib.request, "urlopen", open_):
            for said["now"], behind in ((old, True), (same, True), (records, False), (records + "\n", False), ("<html>", True), ("--output=x", True),
                                        ("0" * 40, True), (urllib.error.URLError("no network"), True)):
                self.assertEqual(publish_deposits.behind(), behind, said["now"])
            mine = self.commit(self.here, "tools", "another tool")
            for said["now"], behind in ((records, False), (same, True)):
                self.assertEqual(publish_deposits.behind(), behind, said["now"])
            # The owner pushes a record while the site is built.
            self.git(self.here, "push", "-q", "origin", "HEAD:main")
            self.git(self.origin, "reset", "-q", "--hard", "main")
            later = self.commit(self.origin, "data/2", "three")
            said["now"] = later
            self.assertFalse(publish_deposits.behind())
            self.assertEqual(self.git(self.here, "rev-parse", "HEAD"), mine)

    def test_the_wait(self):
        answers, waited = [True, True, False], []
        with mock.patch.object(publish_deposits, "behind", lambda: answers.pop(0)), mock.patch.object(publish_deposits.time, "sleep", waited.append), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(publish_deposits.main(["wait"]), 0)
            self.assertEqual((answers, len(waited)), ([], 2))
            answers.append(True)
            with mock.patch.object(publish_deposits, "WAIT_S", 0):
                self.assertEqual(publish_deposits.main(["wait"]), 1)
        self.assertEqual(out.getvalue().splitlines(), ["The site has these records.",
                                                       "The site does not have these records: its last build may have failed. It still shows the ones before."])


if __name__ == "__main__":
    unittest.main()
