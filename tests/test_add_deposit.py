import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))

import add_deposit  # noqa: E402
from packing_verify.records import check_record, fills, proved_value  # noqa: E402

TANS = json.loads((ROOT / "data/records/taninsqu/8.json").read_text(encoding="utf-8"))
SEVEN = dict(TANS, case=dict(TANS["case"], n=7), best={"value": "2", "trivial": True, "sources": [{"name": "Somewhere"}]})
SOURCE = {"name": "Packing Arena", "id": "deposit-7", "license": "CC BY 4.0"}
LINK = "https://arxiv.org/abs/2601.00001"


def deposit(**changes):
    cert = {k: v for k, v in TANS["best"]["certificate"].items() if k not in ("credit", "note")}
    d = {"id": 7, "created_at": "2026-12-21T20:53:00+00:00", "display_name": "Ada",
         "payload": {"format": "packing-arena-submission-1", "case": dict(TANS["case"]), "certificate": cert}}
    d.update(changes)
    return d


def scaled(side):
    """The same 8 tans, in a square a little larger than 2."""
    d = deposit()
    d["payload"]["certificate"]["side"] = side
    return d


def proof(kind="optimality", **changes):
    own = {"value": "2"} if kind == "optimality" else {}
    return deposit(payload=dict({"format": "packing-arena-contribution-1", "case": dict(TANS["case"]), "kind": kind, "url": LINK, **own}, **changes))


def record(value, certificate=None, published=None, **credits):
    r = copy.deepcopy(TANS)
    r["best"] = {"value": value, "found": {"name": "Bob", "date": "2020"}, "sources": [{"name": "Somewhere"}]}
    if fills(r["case"], value):
        r["best"]["fills"] = True
    if published:
        r["best"]["published"] = published
    if certificate:
        r["best"]["certificate"] = certificate
    r["credits"].update(credits)
    return r


class AddDeposit(unittest.TestCase):
    def test_better_value_becomes_the_record(self):
        new, _ = add_deposit.merge(record("2.1+"), deposit())
        self.assertEqual((new["best"]["value"], new["best"]["found"]), ("2", {"name": "Ada", "date": "2026-12-21"}))
        self.assertTrue(check_record(new).ok)

    def test_credit_and_note_of_the_file_are_not_published(self):
        dep = deposit()
        dep["payload"]["certificate"].update(credit={"name": "Mallory"}, note="See https://example.org")
        kept = dict(deposit()["payload"]["certificate"])
        for rec in (None, record("2.1+")):
            self.assertEqual(add_deposit.merge(rec, dep)[0]["best"]["certificate"], kept)
        self.assertEqual(add_deposit.merge(record("2"), dep)[0]["best"]["certificate"], dict(kept, credit={"name": "Ada", "sources": [SOURCE]}))

    def test_a_name_that_cannot_be_published(self):
        # A name of Google or GitHub may hold it: the depositor corrects it, and the owner has nothing to do.
        for rec in (None, record("2.1+"), record("2")):
            for name, why in (("Ada\u200f", "change it on the Account page"), (" ", "no public name"), (None, "no public name")):
                with self.assertRaisesRegex(add_deposit.Refused, why) as refusal:
                    add_deposit.merge(rec, deposit(display_name=name))
                self.assertNotIsInstance(refusal.exception, add_deposit.Unclear)

    def test_a_side_that_cannot_be_told_from_the_value(self):
        with self.assertRaisesRegex(add_deposit.Refused, "cannot be told"):
            add_deposit.merge(record("1+sqrt(44)/sqrt(11)/2"), deposit())

    def test_same_value_adds_missing_coordinates_only(self):
        for value, side, after, digits in (("2", "2", "2", None), ("2", "2.0000004", "2", None), ("2.00+", "2", "2", "2.00+"), ("2.00+", "2.0004", "2.0004", "2.00+")):
            new, _ = add_deposit.merge(record(value), scaled(side))
            self.assertEqual((new["best"]["value"], new["best"].get("published"), new["best"]["found"]["name"]), (after, digits, "Bob"))
            self.assertEqual(new["best"]["certificate"]["credit"]["name"], "Ada")
            self.assertEqual(check_record(new).errors, [])

    def test_the_finder_keeps_a_value_with_the_published_digits(self):
        rec = record("2.0004", scaled("2.0004")["payload"]["certificate"], "2.00+")
        rec["best"]["proved"] = {"name": "Eve"}
        new, what = add_deposit.merge(rec, scaled("2.0001"))
        self.assertEqual((new["best"]["value"], new["best"]["published"], new["best"]["found"]["name"], new["best"]["certificate"]["credit"]["name"]),
                         ("2.0001", "2.00+", "Bob", "Ada"))
        self.assertIn("now 2.0001", what)

    def test_refused(self):
        overlap = deposit()
        overlap["payload"]["certificate"]["placements"] = [{"x": "1/2", "y": "1/2"}] * 8
        proved = record("2.1+")
        proved["best"]["proved"] = {"name": "Eve"}
        for rec, dep in ((TANS, deposit()), (record("1.9+"), deposit()), (record("2.1+"), overlap),
                         (record("2.1+"), deposit(display_name=" ")), (record("2.1+"), deposit(display_name="Ada\x1b[2J\n\u202ex")), (proved, deposit()), 
                         (record("2.2+", lower_bound={"name": "Eve", "value": "2.01"}), deposit())):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(rec, dep)

    def test_credits_of_an_improved_record(self):
        bound = {"name": "Eve", "value": "2"}
        rec = record("2.1+", lower_bound=bound, best_proof={"name": "Max"})
        before = copy.deepcopy(rec)
        new, what = add_deposit.merge(rec, deposit())
        self.assertEqual({k: v for k, v in new["credits"].items() if v}, {"lower_bound": bound})
        self.assertEqual(list(new["credits"]), list(rec["credits"]))
        self.assertIn("credits dropped: best_proof (Max)", what)
        self.assertEqual(rec, before)

    def test_more_precise_coordinates_replace_the_others(self):
        rec = record("2", scaled("2.0000005")["payload"]["certificate"])
        new, what = add_deposit.merge(rec, scaled("2.0000004"))
        self.assertEqual((new["best"]["value"], new["best"]["found"]["name"], new["best"]["certificate"]["side"]), ("2", "Bob", "2.0000004"))
        self.assertEqual(new["best"]["certificate"]["credit"], {"name": "Ada", "sources": [SOURCE]})
        self.assertEqual(new["credits"], rec["credits"])
        for side, why in (("2.0000005", "on file"), ("2.0000009", "on file"), ("2.000001", "worse")):
            with self.assertRaisesRegex(add_deposit.Refused, why):
                add_deposit.merge(rec, scaled(side))

    def test_a_last_digit_gained_is_not_a_record(self):
        # The same eight tans, in a square that was written a little too large.
        rec = record("2.0000005", scaled("2.0000005")["payload"]["certificate"])
        new, what = add_deposit.merge(rec, deposit())
        self.assertEqual((new["best"]["value"], new["best"]["found"]["name"], new["best"]["certificate"]["credit"]["name"]), ("2", "Bob", "Ada"))
        self.assertIn("now 2", what)
        # Not even an exact value may be: here 2.00000049999994.
        rec = record("sqrt(4000002)/1000")
        self.assertEqual(add_deposit.merge(rec, deposit())[0]["best"]["value"], "2")
        rec["best"]["proved"] = {"name": "Eve"}
        with self.assertRaisesRegex(add_deposit.Unclear, "proved optimal by Eve"):
            add_deposit.merge(rec, deposit())

    def test_another_arrangement_changes_nothing(self):
        # Four unit squares, each cut by a diagonal, the other way for two of them.
        places = [("1/2", "1/2"), ("3/2", "1/2"), ("1/2", "3/2"), ("3/2", "3/2")]
        cut = deposit(id=8)
        cut["payload"]["certificate"]["placements"] = [{"x": x, "y": y, "quarter": q} for x, y in places for q in (1, 3)]
        rec, _ = add_deposit.merge(None, deposit())
        with self.assertRaisesRegex(add_deposit.Refused, "coordinates are on file"):
            add_deposit.merge(rec, cut)

    def test_what_a_person_must_look_at(self):
        # Just below a value that its source may have rounded up; below a value that is proved.
        proved = record("2.1+")
        proved["best"]["proved"] = {"name": "Eve"}
        for rec, why in ((record("2.05+"), None), (record("2.005+"), None), (record("2.01+", None), None), (proved, "proved optimal")):
            if why:
                with self.assertRaisesRegex(add_deposit.Unclear, why):
                    add_deposit.merge(rec, deposit())
            else:
                self.assertEqual(add_deposit.merge(rec, deposit())[0]["best"]["found"]["name"], "Ada")
        with self.assertRaisesRegex(add_deposit.Unclear, "may have rounded"):
            add_deposit.merge(record("2.1+"), scaled("2.05"))

    def test_a_deposit_that_is_there_already(self):
        for rec in (None, record("2.1+"), record("2")):
            new, _ = add_deposit.merge(rec, deposit())
            self.assertEqual(add_deposit.merge(new, deposit()), (new, "already there"))
            with self.assertRaisesRegex(add_deposit.Refused, "on file"):
                add_deposit.merge(new, deposit(id=8))

    def test_proof_of_optimality(self):
        # Eight tans fill their square; seven do not.
        about_seven = lambda **changes: proof(**{"case": SEVEN["case"], **changes})
        source = [{"name": "arxiv.org", "url": LINK}]
        for changes, name in (({}, "Ada"), ({"author": " Eve "}, "Eve")):
            new, what = add_deposit.merge(SEVEN, about_seven(**changes))
            self.assertEqual(new, dict(SEVEN, best=dict(SEVEN["best"], proved={"name": name, "sources": source})))
            self.assertEqual(what, "proof that 2 is optimal by %s" % name)
        with self.assertRaisesRegex(add_deposit.Refused, "about the value 2.1, and the record is now 2"):  # improved since the proof was sent
            add_deposit.merge(SEVEN, about_seven(value="2.1"))
        self.assertEqual(add_deposit.merge(SEVEN, about_seven(author="Eve") | {"display_name": ""})[0]["best"]["proved"]["name"], "Eve")
        proved = add_deposit.merge(SEVEN, about_seven(author="Eve"))[0]
        for rec, dep in ((proved, about_seven()), (SEVEN, about_seven() | {"display_name": ""}), (SEVEN, about_seven(bound="2")),
                         (SEVEN, about_seven(url="http://arxiv.org")), (SEVEN, about_seven(case=dict(SEVEN["case"], n=6)))):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(rec, dep)

    def test_a_better_proof_needs_a_decision(self):
        about_seven = lambda author: proof(case=SEVEN["case"], author=author)
        self.assertEqual(add_deposit.merge(SEVEN, about_seven("Eve"), better=True)[0]["best"]["proved"]["name"], "Eve")  # the first one
        rec = add_deposit.merge(SEVEN, about_seven("Eve"))[0]
        for author, was in (("Max", "Eve"), ("Zoe", "Max")):
            with self.assertRaisesRegex(add_deposit.Refused, "by %s is already on file; if this one is better, use --better" % was):
                add_deposit.merge(rec, about_seven(author))
            new, what = add_deposit.merge(rec, about_seven(author), better=True)
            self.assertEqual(new, dict(rec, credits=dict(rec["credits"], best_proof={"name": author, "sources": [{"name": "arxiv.org", "url": LINK}]})))
            self.assertTrue(what.startswith("best proof that 2 is optimal by %s, was by %s" % (author, was)), what)
            rec = new

    def test_no_proof_when_the_pieces_fill_the_container(self):
        self.assertIs(TANS["best"]["fills"], True)
        with self.assertRaisesRegex(add_deposit.Refused, "the pieces fill the container"):
            add_deposit.merge(TANS, proof())
        self.assertIs(add_deposit.merge(record("2.1+"), deposit())[0]["best"]["fills"], True)

    def test_lower_bound(self):
        new, _ = add_deposit.merge(record("2.1+"), proof("lower_bound", bound="3/2"))
        self.assertEqual(new["credits"]["lower_bound"], {"name": "Ada", "sources": [{"name": "arxiv.org", "url": LINK}], "value": "3/2"})
        new, what = add_deposit.merge(new, proof("lower_bound", bound="1.5000000000000000000000001", author="Eve"))
        self.assertEqual(new["credits"]["lower_bound"]["name"], "Eve")
        self.assertIn("was 3/2 by Ada", what)
        for bound in ("1.5000000000000000000000001", "15000000000000000000000001/10000000000000000000000000", "3/2", "1", "2.2", "3"):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(new, proof("lower_bound", bound=bound))
        for value, bound, ok in (("2", "2", True), ("2", "2.0000000001", False), ("2.1+", "2.1", True), ("2.1+", "2.2", False)):
            if ok:
                add_deposit.merge(record(value), proof("lower_bound", bound=bound))
            else:
                with self.assertRaises(add_deposit.Refused):
                    add_deposit.merge(record(value), proof("lower_bound", bound=bound))

    def test_first_record_of_a_case(self):
        new, what = add_deposit.merge(None, deposit())
        self.assertEqual((new["case"], new["best"]["value"], new["best"]["found"]["name"], new["best"]["sources"]), (TANS["case"], "2", "Ada", [SOURCE]))
        self.assertEqual(new["credits"], dict.fromkeys(TANS["credits"]))
        self.assertIn("first record 2 by Ada", what)
        overlap = deposit()
        overlap["payload"]["certificate"]["placements"] = [{"x": "1/2", "y": "1/2"}] * 8
        for dep in (proof(), overlap, deposit(display_name=" ")):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(None, dep)

    def test_value_expression(self):
        for cert, value in (({"side": "2"}, "2"), ({"side": "1", "unit": "0.126"}, "1/0.126"),
                            ({"side": "1", "unit": "0.1*sqrt(3)"}, "1/(0.1*sqrt(3))"), ({"side": "1/2", "unit": "3"}, "(1/2)/3"),
                            ({"side": "\n 2\t+  1 ", "unit": " 1.0"}, "2 + 1"), ({"side": " 2 ", "unit": "3 "}, "2/3")):
            self.assertEqual(proved_value(cert), value)

    def test_file_is_written_only_when_accepted(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp)
            (data / "families.json").write_text((ROOT / "data/families.json").read_text(encoding="utf-8"), encoding="utf-8")
            path = data / "records/taninsqu/8.json"
            path.parent.mkdir(parents=True)
            path.write_text(json.dumps(record("2.1+")), encoding="utf-8")
            dep = data / "deposit.json"
            dep.write_text(json.dumps(deposit()), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 0)
            accepted = path.read_bytes()
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 0)  # already there
            dep.write_text(json.dumps(deposit(id=8)), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 1)
            self.assertEqual(path.read_bytes(), accepted)
            dep.write_text(json.dumps(proof("lower_bound", bound="2")), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 0)
            self.assertEqual(json.loads(path.read_bytes())["credits"]["lower_bound"]["value"], "2")
            accepted = path.read_bytes()
            dep.write_text(json.dumps(proof(author="\ud800")), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 1)
            dep.write_text(json.dumps(proof() | {"display_name": "\ud800"}), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 1)
            dep.write_text(json.dumps(proof()), encoding="utf-8")
            with mock.patch.object(add_deposit, "MAX_FILE_BYTES", len(accepted)):
                self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 1)
            self.assertEqual(path.read_bytes(), accepted)
            path.unlink()  # a covered case without a record
            for payload, status in ((proof()["payload"], 1), (deposit()["payload"], 0)):
                dep.write_text(json.dumps(deposit(payload=payload)), encoding="utf-8")
                self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), status)
                self.assertEqual(path.is_file(), status == 0)
            self.assertTrue(check_record(json.loads(path.read_bytes())).ok)
            dep.write_text(json.dumps(deposit(payload=dict(deposit()["payload"], case=dict(TANS["case"], n=1001)))), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 1)


if __name__ == "__main__":
    unittest.main()
