import copy
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests")]

import add_deposit  # noqa: E402
from certified import bundle_of, claim_of  # noqa: E402
from packing_verify import certificates, store  # noqa: E402
from packing_verify.names import credited_names  # noqa: E402
from packing_verify.records import check_record, check_submission, fills, proved_value  # noqa: E402

TANS = store.read(ROOT / "data/records/taninsqu/8.json")
SEVEN = dict(TANS, case=dict(TANS["case"], n=7), best={"value": "2", "trivial": True, "sources": [{"name": "Somewhere"}]})
SOURCE = {"name": "Packing Arena", "id": "deposit-7", "license": "CC BY 4.0"}
EVE = {"name": "Eve", "sources": [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}]}  # and her proofs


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


def proof(kind="optimality", n=8, owner="ada-l", lean=b"x", **changes):
    """changes: of the contribution, but not of its certificate."""
    value = changes.pop("bound" if kind == "lower_bound" else "value", "2")
    claim = claim_of("taninsqu", n, "optimal" if kind == "optimality" else kind, value, lean, owner)
    return deposit(payload=dict({"format": "packing-arena-contribution-1", "case": claim["case"], "kind": kind, "value" if kind == "optimality" else "bound": value,
                                 "certificate": bundle_of(claim)}, **changes))


def credit(dep, **more):
    """What a proof brings to its author."""
    claim = certificates.read(dep["payload"]["certificate"])
    return {"name": certificates.author(claim), "date": claim["date"], "sources": [{"name": "GitHub", "url": certificates.proof_url(claim)}],
            "lean": certificates.credit_of(claim), **more}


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

    def test_what_the_depositor_says_of_ai_is_in_the_credit(self):
        for ai, more in ((True, {"ai": True}), (False, {}), (None, {})):
            new, _ = add_deposit.merge(record("2.1+"), deposit(ai=ai))
            self.assertEqual(new["best"]["found"], {"name": "Ada", "date": "2026-12-21", **more})
            new, _ = add_deposit.merge(record("2"), deposit(ai=ai))
            self.assertEqual((new["best"]["found"]["name"], new["best"]["certificate"]["credit"]), ("Bob", {"name": "Ada", "sources": [SOURCE], **more}))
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

    def test_a_side_below_the_coordinates_is_a_record_whatever_the_published_digits(self):
        rec = record("2.0004", scaled("2.0004")["payload"]["certificate"], "2.00+")
        new, what = add_deposit.merge(rec, scaled("2.0003999"))
        self.assertEqual((new["best"]["value"], new["best"].get("published"), new["best"]["found"]["name"]), ("2.0003999", None, "Ada"))
        self.assertNotIn("credit", new["best"]["certificate"])
        self.assertIn("was 2.0004", what)
        rec["best"]["proved"] = EVE
        with self.assertRaisesRegex(add_deposit.Unclear, "proved optimal by Eve"):
            add_deposit.merge(rec, scaled("2.0003999"))

    def test_the_digits_of_the_finder_when_the_coordinates_are_of_somebody_else(self):
        """The finder may have gone that low: the name stays, and the coordinates are of the last one."""
        rec = record("2.0004", dict(scaled("2.0004")["payload"]["certificate"], credit={"name": "Zoe"}), "2.00+")
        for side in ("2.0003999", "2.0001", "2"):
            new, what = add_deposit.merge(rec, scaled(side))
            best = new["best"]
            self.assertEqual((best["value"], best["published"], best["found"]["name"], best["certificate"]["credit"]["name"]), (side, "2.00+", "Bob", "Ada"))
            self.assertEqual((check_record(new).errors, new["credits"]), ([], rec["credits"]))
            self.assertIn("coordinates by Ada", what)
        rec["best"]["published"] = "2.0003+"  # a value that is below all that these digits can mean
        self.assertEqual(add_deposit.merge(rec, scaled("2.0002"))[0]["best"]["found"]["name"], "Ada")

    def test_refused(self):
        overlap = deposit()
        overlap["payload"]["certificate"]["placements"] = [{"x": "1/2", "y": "1/2"}] * 8
        proved = record("2.1+")
        proved["best"]["proved"] = EVE
        for rec, dep in ((TANS, deposit()), (record("1.9+"), deposit()), (record("2.1+"), overlap),
                         (record("2.1+"), deposit(display_name=" ")), (record("2.1+"), deposit(display_name="Ada\x1b[2J\n\u202ex")), (proved, deposit()), 
                         (record("2.2+", lower_bound=dict(EVE, value="2.01")), deposit())):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(rec, dep)

    def test_credits_of_an_improved_record(self):
        bound = dict(EVE, value="2.01")
        rec = record("2.1+", lower_bound=bound, best_proof=dict(EVE, name="Max"))
        before = copy.deepcopy(rec)
        new, what = add_deposit.merge(rec, scaled("2.05"))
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

    def test_smaller_is_smaller(self):
        # The same eight tans, in a square that was written a little too large: that was for its finder to see.
        for value, side in (("2.0000005", "2"), ("2.0000005", "2.0000004989"), ("2.000000002", "2")):
            new, _ = add_deposit.merge(record(value, scaled(value)["payload"]["certificate"]), scaled(side))
            self.assertEqual((new["best"]["value"], new["best"]["found"]["name"]), (side, "Ada"))
        # Not the last decimals of the same coordinates.
        with self.assertRaisesRegex(add_deposit.Refused, "on file"):
            add_deposit.merge(record("2.000000001", scaled("2.000000001")["payload"]["certificate"]), deposit())
        # An exact value as well: here 2.00000049999994.
        rec = record("sqrt(4000002)/1000")
        self.assertEqual(add_deposit.merge(rec, deposit())[0]["best"]["found"]["name"], "Ada")
        rec["best"]["proved"] = EVE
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
        # Below a value that is proved; not just below the digits of a source, even by less than the last one.
        proved = record("2.1+")
        proved["best"]["proved"] = EVE
        with self.assertRaisesRegex(add_deposit.Unclear, "proved optimal"):
            add_deposit.merge(proved, deposit())
        for value, side in (("2.05+", "2"), ("2.005+", "2"), ("2.1+", "2.05"), ("2.00001+", "2.000009999")):
            self.assertEqual(add_deposit.merge(record(value), scaled(side))[0]["best"]["found"]["name"], "Ada")

    def test_a_deposit_that_is_there_already(self):
        for rec in (None, record("2.1+"), record("2")):
            new, _ = add_deposit.merge(rec, deposit())
            self.assertEqual(add_deposit.merge(new, deposit()), (new, "already there"))
            with self.assertRaisesRegex(add_deposit.Refused, "on file"):
                add_deposit.merge(new, deposit(id=8))

    def test_proof_of_optimality(self):
        # Eight tans fill their square; seven do not.
        seven = proof(n=7)
        new, what = add_deposit.merge(SEVEN, seven)
        self.assertEqual(new, dict(SEVEN, best=dict(SEVEN["best"], proved=credit(seven))))
        self.assertEqual(what, "proof that 2 is optimal by ada-l")  # not by the depositor
        bound = dict(SEVEN, credits=dict(SEVEN["credits"], lower_bound=dict(EVE, value="1.99")))
        self.assertEqual(add_deposit.merge(bound, seven)[0], new)  # the bound has nothing more to say
        with self.assertRaisesRegex(add_deposit.Refused, "about the value 21/10, and the record is now 2"):  # improved since the proof was sent
            add_deposit.merge(SEVEN, proof(n=7, value="21/10"))
        without = proof(n=7)
        del without["payload"]["certificate"]
        for dep, why in ((without, "written in Lean"), (proof(n=7, bound="2"), "has no bound"), (proof(n=7, paper="http://arxiv.org"), "paper"),
                         (proof(n=7, url="https://arxiv.org"), "url"), (proof(n=7, case=dict(SEVEN["case"], n=6)), "another case")):
            with self.assertRaisesRegex(add_deposit.Refused, why):
                add_deposit.merge(SEVEN, dep)

    def test_the_first_lean_proof_is_better_than_one_on_paper(self):
        rec = copy.deepcopy(SEVEN)
        rec["best"]["proved"] = EVE
        new, what = add_deposit.merge(rec, proof(n=7))
        self.assertEqual((new["best"]["proved"], new["credits"]["best_proof"]), (EVE, credit(proof(n=7))))
        self.assertTrue(what.startswith("best proof that 2 is optimal by ada-l, was by Eve"), what)

    def test_no_proof_when_the_pieces_fill_the_container(self):
        self.assertIs(TANS["best"]["fills"], True)
        with self.assertRaisesRegex(add_deposit.Refused, "the pieces fill the container"):
            add_deposit.merge(TANS, proof())
        self.assertIs(add_deposit.merge(record("2.1+"), deposit())[0]["best"]["fills"], True)

    def test_lower_bound(self):
        first = proof("lower_bound", bound="5/2")
        new, _ = add_deposit.merge(record("3.1+"), first)
        self.assertEqual(new["credits"]["lower_bound"], credit(first, value="5/2"))
        new, what = add_deposit.merge(new, proof("lower_bound", bound="2.500002", owner="eve-l"))
        self.assertEqual(new["credits"]["lower_bound"]["name"], "eve-l")
        self.assertIn("was 5/2 by ada-l", what)
        for bound in ("2.500002", "2500002/1000000", "2.500002000000001", "2.500003", "5/2", "1", "3.2", "4"):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(new, proof("lower_bound", bound=bound))
        add_deposit.merge(new, proof("lower_bound", bound="2.5000030000001"))
        for value, bound, ok in (("5/2", "5/2", True), ("5/2", "2.5000000001", False), ("2.1+", "2.1", True), ("2.1+", "2.2", False)):
            if ok:
                add_deposit.merge(record(value), proof("lower_bound", bound=bound))
            else:
                with self.assertRaises(add_deposit.Refused):
                    add_deposit.merge(record(value), proof("lower_bound", bound=bound))

    def test_the_bound_that_the_areas_give(self):
        for bound in ("1", "2", "sqrt(4)", "2.000001"):  # 8 tans have the area of a square of side 2
            with self.assertRaisesRegex(add_deposit.Refused, "no proof is needed: the areas alone give the bound 2.00000000"):
                add_deposit.merge(record("2.1+"), proof("lower_bound", bound=bound))
        add_deposit.merge(record("2.1+"), proof("lower_bound", bound="2.0000011"))

    def test_no_bound_when_the_record_is_proved(self):
        proved = record("5/2")
        proved["best"]["proved"] = dict(EVE, name="Max")
        for rec, value, why in ((proved, "5/2", "no bound is needed: 5/2 is already proved optimal"), (TANS, "2", "the pieces fill the container")):
            with self.assertRaisesRegex(add_deposit.Refused, why):
                add_deposit.merge(rec, proof("lower_bound", bound=value))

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
            signature = mock.patch.object(certificates, "check_signature")
            signature.start()
            self.addCleanup(signature.stop)
            path.write_text(json.dumps(record("2.1+")), encoding="utf-8")
            dep.write_text(json.dumps(proof("lower_bound", bound="2.05")), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 0)
            self.assertEqual(json.loads(path.read_bytes())["credits"]["lower_bound"]["value"], "2.05")
            accepted = path.read_bytes()
            dep.write_text(json.dumps(proof(paper="\ud800")), encoding="utf-8")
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


class Names(unittest.TestCase):
    """A name that the records already have is published when the site owner has confirmed it."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = Path(tmp.name)
        (self.data / "families.json").write_text((ROOT / "data/families.json").read_text(encoding="utf-8"), encoding="utf-8")
        other = copy.deepcopy(SEVEN)
        other["best"] = dict(record("2.1+")["best"], found={"name": "David Ellsworth, Li Wei"})
        self.path(7).parent.mkdir(parents=True)
        self.path(7).write_text(json.dumps(other, ensure_ascii=False), encoding="utf-8")

    def path(self, n):
        return self.data / "records/taninsqu" / ("%d.json" % n)

    def publish(self, name, *confirmed):
        file = self.data / "deposit.json"
        file.write_text(json.dumps(deposit(display_name=name, confirmed_names=list(confirmed))), encoding="utf-8")
        said = io.StringIO()
        with redirect_stdout(said):
            status = add_deposit.main([str(file), "--data", str(self.data)])
        self.assertEqual(self.path(8).is_file(), status == 0, name)
        store.write({self.path(8): None})
        return status, said.getvalue()

    def test_a_new_name(self):
        for name in ("Ada", "David", "Ellsworth", "Li", "Wei Zhang", "\U0001f600"):
            self.assertEqual(self.publish(name)[0], 0, name)

    def test_the_name_of_somebody_else(self):
        for name in ("David Ellsworth", "  david ELLSWORTH", "Ellsworth David", "DavidEllsworth", "David-Ellsworth", "D\u00e1vid Ellsworth", "D\u0430vid \u0395llsw\u043erth",
                     "David\u00a0Ellsworth", "David E11sworth", "David Ellsvvorth", "Dav\u0131d E\u0142lsw\u00f8rth", "D\u1d00vid Ell\u017fworth",
                     "\U0001d403avid Ellsworth", "David\u200d Ellsworth", "David Ellsworth (the real one)", "Li Wei", "Somewhere", "David Ellsworth, Li Wei"):
            status, said = self.publish(name)
            self.assertEqual(status, 3, name)
            self.assertTrue(said.startswith("nothing changed: name already credited: %s. If it is yours, " % name.strip()), said)

    def test_the_list_for_the_site(self):
        self.assertEqual(credited_names(self.data), ["David Ellsworth", "David Ellsworth, Li Wei", "Li Wei", "Somewhere"])

    def test_once_confirmed(self):
        self.assertEqual(self.publish("David Ellsworth", "David Ellsworth")[0], 0)
        self.assertEqual(self.publish("David Ellsworth ", "Li Wei", "David Ellsworth")[0], 0)
        self.assertEqual(self.publish("David Ellsworth", "Li Wei")[0], 3)

    def many(self, *deposits, more=()):
        """The exit status of a list, and what is said of each one."""
        file, said = self.data / "deposits.json", io.StringIO()
        file.write_text(json.dumps(deposits), encoding="utf-8")
        with redirect_stdout(said), mock.patch.object(certificates, "check_signature"):
            status = add_deposit.main([str(file), "--data", str(self.data), *more])
        return status, json.loads(said.getvalue())

    def folder(self):
        return {path.relative_to(self.data).as_posix(): path.read_bytes() for path in self.data.glob("*/**/*.json")}

    def test_many_at_once_as_one_by_one(self):
        """The same files, the same words: names, a better packing, a proof about the one before it, a deposit twice."""
        better = [dict(scaled(side), id=i, display_name=name, user=user) for i, side, name, user in (
            (11, "2.2", "Ada", "u"), (12, "2.3", "Ada", "u"), (13, "2.1", "ada", "v"), (14, "2.1", "Ada", "u"), (15, "2.05", "Li Wei", "u"))]
        deposits = [*better, dict(proof("lower_bound", bound="2.05"), id=16), dict(deposit(id=17), user="u"), dict(proof(), id=18), dict(proof(), id=18),
                    dict(proof("lower_bound", bound="2.01"), id=19), dict(deposit(id=20, payload=dict(deposit()["payload"], case=dict(TANS["case"], n=1001))), user="u")]
        before, apart, named = self.folder(), [], set()
        for d in deposits:
            file, said = self.data / "deposit.json", io.StringIO()
            file.write_text(json.dumps(dict(d, confirmed_names=[name for user, name in named if user == d.get("user")])), encoding="utf-8")
            with redirect_stdout(said), mock.patch.object(certificates, "check_signature"):
                apart.append([add_deposit.main([str(file), "--data", str(self.data)]), said.getvalue().strip().split("; also changes")[0]])
            if apart[-1][0] == 0 and "user" in d:
                named.add((d["user"], d["display_name"]))
        after = self.folder()
        self.assertEqual([status for status, _said in apart], [0, 1, 3, 0, 3, 0, 3, 1, 1, 1, 1], apart)
        for path in after.keys() - before.keys():
            (self.data / path).unlink()
        for path, content in before.items():
            (self.data / path).write_bytes(content)
        self.assertEqual(self.many(*deposits), (0, apart))
        self.assertEqual(self.folder(), after)

    def test_many_are_checked_by_several_processors(self):
        """Each one with its own errors, whatever is between them; a few are checked one by one."""
        overlap = deposit(id=99)
        overlap["payload"].update(certificate={"side": "2", "placements": [{"x": "1/2", "y": "1/2"}] * 8}, tightened=True)
        deposits = [dict(scaled("2.%d" % (i + 10)), id=i) for i in range(20)]
        deposits[3:3], deposits[15:15] = [proof()], [overlap]
        same, errors = add_deposit.known(deposits)
        self.assertIs(same, deposits)
        self.assertEqual([i for i, e in enumerate(errors) if e is None], [3])
        self.assertEqual([i for i, e in enumerate(errors) if e], [15])
        self.assertEqual(errors[15], add_deposit.errors_of(overlap["payload"]))
        with self.assertRaisesRegex(add_deposit.Refused, "invalid submission"):
            add_deposit.merge(record("2.1+"), overlap, errors[15])
        self.assertEqual(add_deposit.known(deposits[:9])[1], [None] * 9)
        now, some = add_deposit.known(deposits, 1e-6)
        self.assertLess(len(now), len(deposits))
        self.assertEqual((now, some), (deposits[:len(now)], errors[:len(now)]))

    def test_what_is_not_checked_in_time_waits(self):
        with mock.patch.object(add_deposit, "known", side_effect=lambda deposits, seconds: (deposits[:1], [None])) as known:
            status, said = self.many(dict(deposit(), user="u"), deposit(id=8), deposit(id=9), more=["--seconds", "5"])
        self.assertEqual((known.call_args[0][1], status, [s for s, _what in said]), (5, 0, [0, 4, 4]))
        self.assertTrue(self.path(8).is_file())

    def test_a_record_takes_the_place_of_larger_ones_of_fewer_pieces(self):
        bound = dict(EVE, value="19/10")
        for n, value, credits in ((8, "2.1+", {}), (7, "2.05+", {}), (6, "2.01+", {"lower_bound": bound}), (5, "1.9+", {}), (4, "2.5+", {})):
            old = record(value, **credits)
            self.path(n).write_text(json.dumps(dict(old, case=dict(old["case"], n=n))), encoding="utf-8")
        before = self.folder()
        status, said = self.many(dict(deposit(ai=True), user="u"), dict(deposit(id=8, payload=dict(deposit()["payload"], case=dict(TANS["case"], n=7))), user="u"))
        self.assertEqual((status, [s for s, _what in said]), (0, [0, 1]), said)
        after = {n: store.read(self.path(n)) for n in (7, 6)}
        for n, new in after.items():
            self.assertTrue(check_record(new).ok, n)
            best = new["best"]
            self.assertEqual((best["value"], len(best["certificate"]["placements"]), "fills" in best), ("2", n, False))
            self.assertEqual(best["found"], {"name": "Ada", "date": "2026-12-21", "ai": True, "sources": [dict(SOURCE, id="deposit-7")]})
            self.assertTrue(check_submission({"format": "packing-arena-submission-1", "case": new["case"], "certificate": best["certificate"]})[0].ok)
        self.assertEqual(after[6]["credits"]["lower_bound"], bound)
        self.assertEqual(after[7]["credits"]["lower_bound"]["from"]["n"], 6)
        # The next one is smaller: it stays, and so do those below.
        changed = {k for k, v in self.folder().items() if before.get(k) != v}  # the bound goes to other families
        self.assertEqual({k for k in changed if "/taninsqu/" in k}, {"records/taninsqu/%d.json" % n for n in (8, 7, 6)})

    def test_many_that_do_not_hold_together(self):
        """Only the one that is the cause is left out, with what it brought: its name, its record, the ones that it cut."""
        deposits = [dict(deposit(id=i, display_name=name, payload=dict(deposit()["payload"], case=dict(TANS["case"], n=8))), user=user)
                    for i, name, user in ((7, "Ada", "u"), (8, "Eve", "v"), (9, "Eve", "w"))]
        deposits[0] = dict(scaled("2.2"), id=7, user="u")
        deposits[1] = dict(scaled("2.1"), id=8, display_name="Eve", user="v")
        real, before = add_deposit.carry, self.folder()

        def carry(records, *others):
            if any(r.get("best", {}).get("found", {}).get("name") == "Eve" and r["best"]["value"] == "2.1" for r in records.values()):
                raise add_deposit.Contradiction("two proofs")
            return real(records, *others)

        with mock.patch.object(add_deposit, "carry", carry):
            status, said = self.many(*deposits)
        self.assertEqual((status, [s for s, _what in said]), (0, [0, 3, 0]), said)
        self.assertIn("two proofs: one of the two is wrong", said[1][1])
        self.assertEqual(store.read(self.path(8))["best"]["found"]["name"], "Eve")
        self.assertEqual(store.read(self.path(8))["best"]["value"], "2")
        for path, content in before.items():
            (self.data / path).write_bytes(content)
        with mock.patch.object(add_deposit, "carry", side_effect=add_deposit.Contradiction("two proofs")):
            store.write({self.path(8): None})
            self.assertEqual(self.many(deposit()), (0, [[3, "nothing changed: two proofs: one of the two is wrong"]]))
        self.assertFalse(self.path(8).is_file())

    def test_after_one_that_has_to_wait(self):
        self.path(8).write_text(json.dumps(record("2.1+")), encoding="utf-8")
        file, said = self.data / "deposits.json", io.StringIO()
        file.write_text(json.dumps([proof("lower_bound", bound="2.05"), proof("lower_bound", bound="2.06"), deposit(id=8)]), encoding="utf-8")
        with redirect_stdout(said), mock.patch.object(certificates, "check_signature", side_effect=certificates.Unavailable("no network")) as asked:
            self.assertEqual(add_deposit.main([str(file), "--data", str(self.data)]), 0)
        self.assertEqual([status for status, _said in json.loads(said.getvalue())], [4, 4, 4])
        self.assertEqual(asked.call_count, 1)

    def test_what_brings_nothing_is_refused_all_the_same(self):
        self.path(8).write_text(json.dumps(TANS), encoding="utf-8")
        file = self.data / "deposit.json"
        file.write_text(json.dumps(deposit(display_name="David Ellsworth")), encoding="utf-8")
        with redirect_stdout(io.StringIO()):
            self.assertEqual(add_deposit.main([str(file), "--data", str(self.data)]), 1)


if __name__ == "__main__":
    unittest.main()
