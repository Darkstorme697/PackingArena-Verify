import contextlib
import copy
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "tests")]

import add_deposit  # noqa: E402
import carry_proofs  # noqa: E402
from certified import bundle_of, claim_of  # noqa: E402
from packing_verify import certificates  # noqa: E402
from packing_verify.__main__ import check_file  # noqa: E402
from packing_verify.carry import Contradiction, carry, cases_made_of  # noqa: E402
from packing_verify.records import CUTS, check_record, check_submission, cut_cases, dumps, fills  # noqa: E402


def case(piece, n, container="square"):
    return {"piece": piece, "container": container, "n": n}


def record(shapes, value, proved=None, bound=None, dates=("1999", "2003"), **best):
    """bound: (value, name); dates: of the proof and of the bound."""
    best = {"value": value, "found": {"name": "Bob"}, "sources": [{"name": "Somewhere"}], **best}
    if proved:
        best["proved"] = {"name": proved, "date": dates[0]}
    return {"format": "packing-arena-record-1", "case": shapes, "best": best,
            "credits": {"first_lean_proof": None, "best_proof": None, "lower_bound": bound and {"name": bound[1], "date": dates[1], "value": bound[0]}}}


def carried(target, *others):
    return carry(target, lambda c: next((r for r in others if r["case"] == c), None))


class Cuts(unittest.TestCase):
    def test_the_pieces_are_made_of_these_ones(self):
        # They fill it, as a container of side 1.
        cells = {"square": "a", "domino": "ab", "l-tromino": "abc", "t-tetromino": "defg", "cross": "defgh"}
        at = dict(a=("1/2", "1/2"), b=("3/2", "1/2"), c=("1/2", "3/2"), d=("0", "0"), e=("1", "0"), f=("-1", "0"), g=("0", "-1"), h=("0", "1"))
        six = [{"x": x, "y": y, "quarter": quarter} for x, y, quarter in (
            ("1/2", "sqrt(3)/6", 1), ("0", "sqrt(3)/3", 3), ("-1/2", "sqrt(3)/6", 1), ("-1/2", "-sqrt(3)/6", 3), ("0", "-sqrt(3)/3", 1), ("1/2", "-sqrt(3)/6", 3))]
        for piece, parts in CUTS.items():
            for part, k in parts.items():
                squares = [{"x": at[c][0], "y": at[c][1]} for c in cells.get(piece, "")]
                placements = six if part == "triangle" else squares if part == "square" else [dict(s, quarter=q) for s in squares for q in (0, 2)]
                certificate = {"field": "Q(sqrt3)" if part == "triangle" else "Q", "side": "1", "placements": placements}
                rep, side = check_submission({"format": "packing-arena-submission-1", "case": case(part, k, piece), "certificate": certificate})
                self.assertEqual((rep.errors, side), ([], 1), (part, piece))
                self.assertIs(fills(case(part, k, piece), "1"), True)

    def test_both_ways(self):
        self.assertEqual(cut_cases(case("domino", 6)), [case("square", 12), case("tan", 24)])
        self.assertEqual(cases_made_of(case("square", 12)), [case("domino", 6), case("l-tromino", 4), case("t-tetromino", 3)])
        self.assertEqual((cut_cases(case("circle", 6)), cases_made_of(case("square", 7))), ([], []))


class Carry(unittest.TestCase):
    def test_a_bound(self):
        six, twelve = record(case("domino", 6), "4"), record(case("square", 12), "4", bound=("9929/2500", "Ada"))
        new = carried(six, twelve)
        self.assertEqual(new["credits"]["lower_bound"], {"name": "Ada", "date": "2003", "sources": [{"name": "Somewhere"}], "value": "9929/2500", "from": case("square", 12)})
        self.assertNotIn("proved", new["best"])
        self.assertTrue(check_record(new).ok, check_record(new).errors)
        self.assertIs(carried(new, twelve), new)
        self.assertIsNone(six["credits"]["lower_bound"])
        # It follows the other record, whatever becomes of it.
        twelve["credits"]["lower_bound"].update(name="Eve", value="3.98")
        self.assertEqual(carried(new, twelve)["credits"]["lower_bound"]["name"], "Eve")
        twelve["credits"]["lower_bound"] = None
        self.assertEqual(carried(new, twelve), six)
        self.assertEqual(carried(new), six)

    def test_a_proof(self):
        seven, fourteen = record(case("domino", 7), "4"), record(case("square", 14), "4", proved="Ada")
        new = carried(seven, fourteen)
        self.assertEqual(new["best"]["proved"], {"name": "Ada", "date": "1999", "sources": [{"name": "Somewhere"}], "from": case("square", 14)})
        self.assertIsNone(new["credits"]["lower_bound"])
        self.assertTrue(check_record(new).ok)
        # The best proof is the best one of both.
        fourteen["credits"]["best_proof"] = {"name": "Eve", "sources": [{"name": "Elsewhere"}], "lean": {"sha256": "0" * 64, "bytes": 1}}
        new = carried(new, fourteen)
        self.assertEqual(new["credits"]["best_proof"], {"name": "Eve", "sources": [{"name": "Elsewhere"}], "from": case("square", 14)})
        self.assertTrue(check_record(new).ok)
        self.assertEqual(carried(new), seven)
        # Larger than what is proved of the squares: a bound only.
        five = carried(record(case("domino", 5), "2+5*sqrt(2)/4"), record(case("square", 10), "3+sqrt(2)/2", proved="Ada"))
        self.assertEqual((five["credits"]["lower_bound"]["value"], "proved" in five["best"]), ("3+sqrt(2)/2", False))
        # A bound that the packing reaches is a proof.
        self.assertIn("proved", carried(seven, record(case("square", 14), "4", bound=("4", "Ada")))["best"])

    def test_the_strongest_one(self):
        six = record(case("domino", 6), "4")
        for squares, tans, name in (("3.9", "3.8", "Ada"), ("3.8", "3.9", "Eve")):
            new = carried(six, record(case("square", 12), "4", bound=(squares, "Ada")), record(case("tan", 24), "3.95+", bound=(tans, "Eve")))
            self.assertEqual((new["credits"]["lower_bound"]["name"], new["credits"]["lower_bound"]["value"]), (name, "3.9"))

    def test_who_was_there_first_stays(self):
        twelve = record(case("square", 12), "4", bound=("3.9", "Ada"))
        for own, stays in ((("3.9", "Eve"), True), (("3.95", "Eve"), True), (("3.9000005", "Eve"), True), (("3.8", "Eve"), False), (("3.9", "Ada"), False), (("3.9000005", "Ada"), True)):
            six = record(case("domino", 6), "4", bound=own)
            self.assertEqual(carried(six, twelve) is six, stays, own)
        fourteen = record(case("square", 14), "4", proved="Ada")
        for own, stays in (("Eve", True), ("Ada", False)):
            seven = record(case("domino", 7), "4", proved=own)
            self.assertEqual(carried(seven, fourteen) is seven, stays, own)
        # The first one published has the credit, whatever its author said of these pieces.
        for date, theirs, stays in (("1999-01", "1999", True), ("2026-12-04", "1999", False), ("1999-02-03", "1999-02", True), ("1999-02-03", "1999-01", False), (None, "1999", True), ("2026", None, True)):
            seven = record(case("domino", 7), "4", proved="Eve", dates=(date, None))
            self.assertEqual(carried(seven, record(case("square", 14), "4", proved="Ada", dates=(theirs, None))) is seven, stays, date)
            six = record(case("domino", 6), "4", bound=("3.9", "Eve"), dates=(None, date))
            self.assertEqual(carried(six, record(case("square", 12), "4", bound=("3.9", "Ada"), dates=(None, theirs))) is six, stays, date)
        # A bound says nothing more of a record that somebody has proved.
        self.assertIsNone(carried(record(case("domino", 6), "4", proved="Eve"), twelve)["credits"]["lower_bound"])
        # Its own certificate is worth more than the one of another case.
        six = record(case("domino", 6), "4", bound=("3.9", "Ada"))
        six["credits"]["lower_bound"]["lean"] = {"sha256": "0" * 64, "bytes": 1}
        self.assertIs(carried(six, twelve), six)

    def test_what_is_not_carried(self):
        # From one record to the next one only: the proof itself is the one that is read.
        twelve = record(case("square", 12), "4", bound=("3.9", "Ada"))
        twelve["credits"]["lower_bound"]["from"] = case("tan", 24)
        six = record(case("domino", 6), "4")
        self.assertIs(carried(six, twelve), six)
        # Its own sources, when it has some, are the ones of the proof.
        twelve = record(case("square", 12), "4", bound=("3.9", "Ada"))
        twelve["credits"]["lower_bound"]["sources"] = [{"name": "Elsewhere"}]
        self.assertEqual(carried(six, twelve)["credits"]["lower_bound"]["sources"], [{"name": "Elsewhere"}])
        # The optimum may be below a decimal value: only the digits of the source are sure.
        three = record(case("domino", 3, "circle"), "sqrt(13)/2")
        self.assertIs(carried(three, record(case("square", 6, "circle"), "1.688542968203", proved="Ada")), three)
        new = carried(three, record(case("square", 6, "circle"), "1.688542968203", proved="Ada", published="1.688+"))
        self.assertEqual(new["credits"]["lower_bound"]["value"], "1.688")
        # What the areas say needs nobody.
        nine = record(case("domino", 9), "4.9")
        self.assertIs(carried(nine, record(case("square", 18), "4.8", bound=("sqrt(18)", "Ada"))), nine)
        eight = record(case("domino", 8), "4", fills=True)
        self.assertIs(carried(eight, record(case("square", 16), "4", proved="Ada")), eight)

    def test_one_of_the_two_is_wrong(self):
        with self.assertRaisesRegex(Contradiction, "square in square, n = 14 needs 4, and domino in square, n = 7 has a packing on file with 3.9"):
            carried(record(case("domino", 7), "3.9+"), record(case("square", 14), "4", proved="Ada"))


class Files(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.data = Path(folder.name)
        shutil.copy(ROOT / "data/families.json", self.data)
        for name in ("squinsqu/12", "dominsqu/6", "linsqu/4", "tintsqu/3", "squinsqu/14", "dominsqu/7"):
            source = ROOT / ("data/records/%s.json" % name)
            if source.is_file():
                (self.data / "records" / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(source, self.data / ("records/%s.json" % name))
        signature = mock.patch.object(certificates, "check_signature")
        signature.start()
        self.addCleanup(signature.stop)

    def read(self, name):
        return json.loads((self.data / ("records/%s.json" % name)).read_text(encoding="utf-8"))

    def write(self, name, record):
        (self.data / ("records/%s.json" % name)).write_text(dumps(record), encoding="utf-8")

    def errors(self, name):
        return check_file(str(self.data / ("records/%s.json" % name)))[0].errors

    def send(self, family, n, kind, value):
        claim = claim_of(family, n, kind, value)
        payload = {"format": "packing-arena-contribution-1", "case": claim["case"], "kind": "optimality" if kind == "optimal" else kind,
                   "value" if kind == "optimal" else "bound": value, "certificate": bundle_of(claim)}
        (self.data / "deposit.json").write_text(json.dumps({"id": 7, "created_at": "2026-12-24T00:00:00", "display_name": "Ada", "payload": payload}), encoding="utf-8")
        said = io.StringIO()
        with contextlib.redirect_stdout(said):
            code = add_deposit.main([str(self.data / "deposit.json"), "--data", str(self.data)])
        return code, said.getvalue()

    def test_a_deposit_goes_to_the_other_records(self):
        code, said = self.send("squinsqu", 12, "lower_bound", "3.99")
        self.assertEqual(code, 0, said)
        self.assertIn("; also for dominsqu/6, linsqu/4", said)
        for name in ("dominsqu/6", "linsqu/4"):
            bound = self.read(name)["credits"]["lower_bound"]
            self.assertEqual((bound["value"], bound["from"], "lean" in bound), ("3.99", case("square", 12), False))
            self.assertEqual(self.errors(name), [])
        # The same thing for the dominoes teaches nothing more.
        self.assertEqual(self.send("dominsqu", 6, "lower_bound", "3.99")[0], 1)
        self.assertEqual(self.send("squinsqu", 12, "optimal", "4")[0], 0)
        self.assertEqual([self.read(name)["best"]["proved"]["from"] for name in ("dominsqu/6", "linsqu/4")], [case("square", 12)] * 2)
        self.assertEqual([self.read(name)["credits"]["lower_bound"] for name in ("dominsqu/6", "linsqu/4")], [None] * 2)
        code, said = self.send("dominsqu", 6, "optimal", "4")
        self.assertEqual((code, said), (1, "nothing changed: no proof is needed: it follows from the one about square in square, n = 12; a shorter one goes there\n"))

    def test_a_deposit_against_another_record(self):
        four = self.read("linsqu/4")
        four["best"] = {"value": "3.98+", "found": {"name": "Bob"}, "sources": [{"name": "Somewhere"}]}
        self.write("linsqu/4", four)
        before = {p: p.read_bytes() for p in self.data.glob("records/*/*.json")}
        code, said = self.send("squinsqu", 12, "lower_bound", "3.99")
        self.assertEqual(code, 3)
        self.assertIn("one of the two is wrong", said)
        self.assertEqual({p: p.read_bytes() for p in self.data.glob("records/*/*.json")}, before)

    def test_the_check_of_the_data(self):
        self.assertEqual(self.errors("dominsqu/6"), [])
        six = self.read("dominsqu/6")
        for change in ({"name": "Eve"}, {"value": "3.99"}):
            wrong = copy.deepcopy(six)
            wrong["credits"]["lower_bound"].update(change)
            self.write("dominsqu/6", wrong)
            self.assertEqual(self.errors("dominsqu/6"), ['the credits with "from" are not those that the other records give: run tools/carry_proofs.py'])
        with contextlib.redirect_stdout(io.StringIO()):
            carry_proofs.main(["--data", str(self.data)])
        self.assertEqual(self.read("dominsqu/6"), six)
        for change in ({"from": case("square", 13)}, {"from": case("square", 12, "circle")}, {"from": 12}, {"lean": {"sha256": "0" * 64, "bytes": 1}}):
            wrong = copy.deepcopy(six)
            wrong["credits"]["lower_bound"].update(change)
            self.assertFalse(check_record(wrong).ok, change)
        # A file alone, away from the others, is only checked by itself.
        (self.data / "families.json").unlink()
        self.assertEqual(self.errors("dominsqu/6"), [])


if __name__ == "__main__":
    unittest.main()
