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
from packing_verify import certificates, store  # noqa: E402
from packing_verify.files import check_file  # noqa: E402
from packing_verify.__main__ import main as verify  # noqa: E402
from packing_verify.carry import Contradiction, carry, case_of, key_of, load, n_max, name_of, problems  # noqa: E402
from packing_verify.free import ONE  # noqa: E402
from packing_verify.records import CUTS, area_side, check_record, check_submission, compare_values, dumps, fills, is_exact, known_digits, value_interval  # noqa: E402
from packing_verify.shapes import FREE  # noqa: E402


def case(piece, n, container="square"):
    return {"piece": piece, "container": container, "n": n}


SOURCES = [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}]


def record(shapes, value, proved=None, bound=None, dates=("1999", "2003"), **best):
    """bound: (value, name); dates: of the proof and of the bound."""
    best = {"value": value, "found": {"name": "Bob"}, "sources": [{"name": "Somewhere"}], **best}
    if proved:
        best["proved"] = {"name": proved, "date": dates[0], "sources": SOURCES}
    return {"format": "packing-arena-record-1", "case": shapes, "best": best,
            "credits": {"first_lean_proof": None, "best_proof": None, "lower_bound": bound and {"name": bound[1], "date": dates[1], "sources": SOURCES, "value": bound[0]}}}


def carried(target, *others):
    return carry({key_of(r["case"]): r for r in (target, *others)}).get(key_of(target["case"]), target)


class Cuts(unittest.TestCase):
    def test_the_pieces_are_made_of_these_ones(self):
        # They fill it, as a container of side 1.
        cells = {"square": "a", "domino": "ab", "l-tromino": "abc", "t-tetromino": "defg", "x-pentomino": "defgh"}
        at = dict(a=("1/2", "1/2"), b=("3/2", "1/2"), c=("1/2", "3/2"), d=("0", "0"), e=("1", "0"), f=("-1", "0"), g=("0", "-1"), h=("0", "1"))
        six = [{"x": x, "y": y, "quarter": quarter} for x, y, quarter in (
            ("1/2", "sqrt(3)/6", 1), ("0", "sqrt(3)/3", 3), ("-1/2", "sqrt(3)/6", 1), ("-1/2", "-sqrt(3)/6", 3), ("0", "-sqrt(3)/3", 1), ("1/2", "-sqrt(3)/6", 3))]
        for piece, parts in CUTS.items():
            for part, k in parts.items():
                squares = [{"x": at[c][0], "y": at[c][1]} for c in cells.get(piece, "")]
                around = [{"x": "0", "y": "0", "quarter": q} for q in ((0, 2) if part == "semicircle" else range(k))]
                placements = six if part == "triangle" else around if "circle" in part else squares if part == "square" else [dict(s, quarter=q) for s in squares for q in (0, 2)]
                certificate = {"field": "Q(sqrt3)" if part == "triangle" else "Q", "side": "1", "placements": placements}
                rep, side = check_submission({"format": "packing-arena-submission-1", "case": case(part, k, piece), "certificate": certificate})
                self.assertEqual((rep.errors, side), ([], 1), (part, piece))
                self.assertIs(fills(case(part, k, piece), "1"), True)


class Carry(unittest.TestCase):
    def test_a_bound(self):
        six, twelve = record(case("domino", 6), "4"), record(case("square", 12), "4", bound=("9929/2500", "Ada"))
        new = carried(six, twelve)
        self.assertEqual(new["credits"]["lower_bound"], {"name": "Ada", "date": "2003", "sources": SOURCES, "value": "9929/2500", "from": case("square", 12), "through": [case("square", 2, "domino")]})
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
        self.assertEqual(new["best"]["proved"], {"name": "Ada", "date": "1999", "sources": SOURCES, "from": case("square", 14), "through": [case("square", 2, "domino")]})
        self.assertIsNone(new["credits"]["lower_bound"])
        self.assertTrue(check_record(new).ok)
        fourteen["best"]["proved"]["ai"] = True
        self.assertIs(carried(seven, fourteen)["best"]["proved"]["ai"], True)
        del fourteen["best"]["proved"]["ai"]
        # The best proof is the best one of both.
        fourteen["credits"]["best_proof"] = {"name": "Eve", "sources": SOURCES, "lean": {"sha256": "0" * 64, "bytes": 1}}
        new = carried(new, fourteen)
        self.assertEqual(new["credits"]["best_proof"], {"name": "Eve", "sources": SOURCES, "from": case("square", 14), "through": [case("square", 2, "domino")]})
        self.assertTrue(check_record(new).ok)
        self.assertEqual(carried(new), seven)
        # Larger than what is proved of the squares: a bound only.
        five = carried(record(case("domino", 5), "2+5*sqrt(2)/4"), record(case("square", 10), "3+sqrt(2)/2", proved="Ada"))
        self.assertEqual((five["credits"]["lower_bound"]["value"], "proved" in five["best"]), ("3+sqrt(2)/2", False))
        # Its own bound has nothing more to say.
        self.assertEqual(carried(record(case("domino", 7), "4", bound=("3.99", "Eve")), fourteen)["credits"], new["credits"])
        # A bound that the packing reaches is a proof.
        self.assertIn("proved", carried(seven, record(case("square", 14), "4", bound=("4", "Ada")))["best"])

    def test_the_strongest_one(self):
        six = record(case("domino", 6), "4")
        for squares, tans, name in (("3.9", "3.8", "Ada"), ("3.8", "3.9", "Eve")):
            new = carried(six, record(case("square", 12), "4", bound=(squares, "Ada")), record(case("tan", 24), "3.95+", bound=(tans, "Eve")))
            self.assertEqual((new["credits"]["lower_bound"]["name"], new["credits"]["lower_bound"]["value"]), (name, "3.9"))

    def test_who_was_there_first_stays(self):
        twelve = record(case("square", 12), "4", bound=("3.9", "Ada"))
        for own, stays in ((("3.9", "Eve"), True), (("3.95", "Eve"), True), (("3.9000005", "Eve"), True), (("3.8", "Eve"), False), (("3.9", "Ada"), True)):
            six = record(case("domino", 6), "4", bound=own)
            self.assertEqual(carried(six, twelve) is six, stays, own)
        fourteen = record(case("square", 14), "4", proved="Ada")
        for own in ("Eve", "Ada"):  # of the same day
            seven = record(case("domino", 7), "4", proved=own)
            self.assertIs(carried(seven, fourteen), seven, own)
        # The first one published has the credit, whatever its author said of these pieces.
        for date, theirs, stays in (("1999-01", "1999", True), ("2026-12-04", "1999", False), ("1999-02-03", "1999-02", True), ("1999-02-03", "1999-01", False), (None, "1999", True), ("2026", None, True)):
            seven = record(case("domino", 7), "4", proved="Eve", dates=(date, None))
            self.assertEqual(carried(seven, record(case("square", 14), "4", proved="Ada", dates=(theirs, None))) is seven, stays, date)
            six = record(case("domino", 6), "4", bound=("3.9", "Eve"), dates=(None, date))
            self.assertEqual(carried(six, record(case("square", 12), "4", bound=("3.9", "Ada"), dates=(None, theirs))) is six, stays, date)
        # A bound says nothing more of a record that somebody has proved.
        self.assertIsNone(carried(record(case("domino", 6), "4", proved="Eve"), twelve)["credits"]["lower_bound"])
        # Its own certificate is worth more than the one of another case.
        six = record(case("domino", 6), "4", bound=("3.9", "Ada"), dates=(None, "2026"))
        six["credits"]["lower_bound"]["lean"] = {"sha256": "0" * 64, "bytes": 1}
        self.assertIs(carried(six, twelve), six)

    def test_what_is_not_carried(self):
        # A credit that comes from elsewhere says nothing without the proof itself.
        twelve = record(case("square", 12), "4", bound=("3.9", "Ada"))
        twelve["credits"]["lower_bound"]["from"] = case("tan", 24)
        six = record(case("domino", 6), "4")
        self.assertIs(carried(six, twelve), six)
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
        # Nor what is measured: one circle in a square, which nine of them in another one prove too.
        one = record(case("circle", 1), "2", fills=True)
        self.assertIs(carried(one, record(case("circle", 9), "6", proved="Ada"), record(case("square", 9), "3", certificate={})), one)

    def test_from_a_container_to_another(self):
        # Two dominoes make a square: 16 circles in it are 8 in each half.
        halves = record(case("domino", 2), "2", certificate={})
        sixteen = record(case("circle", 16), "8", proved="Ada")
        new = carried(record(case("circle", 8, "domino"), "4"), sixteen, halves)
        self.assertEqual((new["best"]["proved"]["from"], new["best"]["proved"]["through"]), (case("circle", 16), [case("domino", 2)]))
        self.assertTrue(check_record(new).ok, check_record(new).errors)
        # Without coordinates, nothing says that two dominoes make a square.
        del halves["best"]["certificate"]
        eight = record(case("circle", 8, "domino"), "4")
        self.assertIs(carried(eight, sixteen, halves), eight)

    def test_from_a_piece_to_one_that_holds_it(self):
        inside = record(case("circle", 1, "octagon"), "2*sqrt(2)-2", certificate={})
        nine = record(case("circle", 9), "6", proved="Ada")
        new = carried(record(case("octagon", 9), "3+3*sqrt(2)"), nine, inside)
        self.assertEqual((new["best"]["proved"]["from"], new["best"]["proved"]["through"]), (case("circle", 9), [case("circle", 1, "octagon")]))
        # The bound of a larger packing is written just below 6/(2*sqrt(2)-2) = 7.24264068711928...
        bound = carried(record(case("octagon", 9), "7.3+"), nine, inside)["credits"]["lower_bound"]
        self.assertEqual(bound["value"], "7.242640687119")
        # Both at once, whatever the order.
        halves = record(case("domino", 2), "2", certificate={})
        new = carried(record(case("octagon", 8, "domino"), "2+2*sqrt(2)"), record(case("circle", 16), "8", proved="Ada"), halves, inside)
        self.assertCountEqual(new["best"]["proved"]["through"], [case("circle", 1, "octagon"), case("domino", 2)])

    def test_to_more_pieces(self):
        # 23 squares are not in a smaller square than 22.
        old, new = (record(case("square", n), "5", proved=who, dates=(date, None)) for n, who, date in ((22, "Ada", "2018-10"), (23, "Eve", "2026-09-04")))
        credit = carried(new, old)["best"]["proved"]
        self.assertEqual((credit["name"], credit["from"], "through" in credit), ("Ada", case("square", 22), False))
        self.assertTrue(check_record(carried(new, old)).ok)
        self.assertIs(carried(old, new), old)
        twelve = carried(record(case("domino", 12), "5"), old)
        self.assertEqual(twelve["best"]["proved"]["from"], case("square", 22))

    def test_the_first_one_of_several(self):
        seven = record(case("domino", 7), "4")
        others = [record(case("square", 14), "4", proved="Ada", dates=("2001-06", None)), record(case("tan", 28), "4", proved="Eve", dates=("2001", None))]
        for order in (others, others[::-1]):
            self.assertEqual(carried(seven, *order)["best"]["proved"]["name"], "Ada")
        # On the same day, the closest case.
        fewer = record(case("square", 13), "4", proved="Bob", dates=("2001-06", None))
        self.assertEqual(carried(seven, fewer, others[0])["best"]["proved"]["from"], case("square", 14))
        others[1]["best"]["proved"]["date"] = "1999"
        self.assertEqual(carried(seven, *others)["best"]["proved"]["name"], "Eve")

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
                self.write(name, store.read(source))
        signature = mock.patch.object(certificates, "check_signature")
        signature.start()
        self.addCleanup(signature.stop)

    def read(self, name):
        return store.read(self.data / ("records/%s.json" % name))

    def write(self, name, record):
        (self.data / ("records/%s.json" % name)).write_text(dumps(record), encoding="utf-8")

    def errors(self, name):
        return check_file(str(self.data / ("records/%s.json" % name))).errors

    def send(self, family, n, kind, value):
        claim = claim_of(family, n, kind, value)
        payload = {"format": "packing-arena-contribution-1", "case": claim["case"], "kind": "optimality" if kind == "optimal" else kind,
                   "value" if kind == "optimal" else "bound": value, "certificate": bundle_of(claim)}
        return self.deposit(payload)

    def deposit(self, payload, name="Ada"):
        (self.data / "deposit.json").write_text(json.dumps({"id": 7, "created_at": "2026-12-24T00:00:00", "display_name": name, "payload": payload}), encoding="utf-8")
        said = io.StringIO()
        with contextlib.redirect_stdout(said):
            code = add_deposit.main([str(self.data / "deposit.json"), "--data", str(self.data)])
        return code, said.getvalue()

    def test_a_deposit_goes_to_the_other_records(self):
        code, said = self.send("squinsqu", 12, "lower_bound", "3.99")
        self.assertEqual(code, 0, said)
        self.assertIn(" other record(s), such as ", said)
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

    def test_a_case_without_a_record(self):
        self.send("squinsqu", 12, "lower_bound", "3.99")
        thirteen = self.read("squinsqu/13")
        self.assertEqual((list(thirteen), thirteen["credits"]["lower_bound"]["value"], thirteen["credits"]["lower_bound"]["from"]),
                         (["format", "case", "credits"], "3.99", case("square", 12)))
        self.assertEqual(self.errors("squinsqu/13"), [])
        self.assertEqual(problems(self.data), [])
        # A proof about it, then its first packing, which keeps the bound.
        self.assertIn("there is no packing on file", self.send("squinsqu", 13, "optimal", "4")[1])
        self.assertEqual(self.send("squinsqu", 13, "lower_bound", "3.995")[0], 0)
        own = self.read("squinsqu/13")["credits"]["lower_bound"]
        self.assertEqual((own["value"], "lean" in own), ("3.995", True))
        placements = [{"x": "%d.5" % x, "y": "%d.5" % y} for x in range(4) for y in range(4)][:13]
        for side, code in (("3.9", 1), ("4", 0)):
            payload = {"format": "packing-arena-submission-1", "case": case("square", 13), "certificate": {"field": "Q", "side": side, "placements": placements}}
            self.assertEqual(self.deposit(payload, "Bob Stone")[0], code)
        self.assertEqual((self.read("squinsqu/13")["best"]["value"], self.read("squinsqu/13")["credits"]["lower_bound"]), ("4", own))
        # Nothing is left of a bound when the proof goes.
        self.assertEqual(self.errors("squinsqu/12"), [])
        for name in ("squinsqu/12", "squinsqu/13", "squinsqu/14"):
            r = self.read(name)
            self.write(name, dict(r, best={k: v for k, v in r["best"].items() if k != "proved"}, credits=dict.fromkeys(r["credits"])))
        with contextlib.redirect_stdout(io.StringIO()):
            carry_proofs.main(["--data", str(self.data)])
        self.assertEqual(problems(self.data), [])
        self.assertEqual([p.stem for p in self.data.glob("records/*/*.json") if "best" not in json.loads(p.read_text(encoding="utf-8"))], [])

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
        with contextlib.redirect_stdout(io.StringIO()):
            carry_proofs.main(["--data", str(self.data)])  # these few records alone
        self.assertEqual(problems(self.data), [])
        six = self.read("dominsqu/6")
        for change in ({"name": "Eve"}, {"value": "3.99"}):
            wrong = copy.deepcopy(six)
            wrong["credits"]["lower_bound"].update(change)
            self.write("dominsqu/6", wrong)
            self.assertEqual(self.errors("dominsqu/6"), [])  # by itself
            told = ['the credits with "from" are not those that the other records give (domino in square, n = 6): run tools/carry_proofs.py']
            self.assertEqual(problems(self.data), told)
            said = io.StringIO()
            with contextlib.redirect_stdout(said):
                self.assertEqual(verify([str(self.data), "--quiet"]), 1)
            self.assertIn(told[0], said.getvalue())
        with contextlib.redirect_stdout(io.StringIO()):
            carry_proofs.main(["--data", str(self.data)])
        self.assertEqual(self.read("dominsqu/6"), six)
        for change in ({"from": case("domino", 6)}, {"from": case("blob", 12)}, {"from": 12}, {"through": []}, {"through": 3}, {"through": [12]}, {"lean": {"sha256": "0" * 64, "bytes": 1}}):
            wrong = copy.deepcopy(six)
            wrong["credits"]["lower_bound"].update(change)
            self.assertFalse(check_record(wrong).ok, change)
        wrong = copy.deepcopy(six)
        del wrong["credits"]["lower_bound"]["from"]
        self.assertFalse(check_record(wrong).ok)
        six["best"].update(value="3.95+", found={"name": "Bob"})
        del six["best"]["certificate"], six["best"]["trivial"], six["credits"]["lower_bound"]
        self.write("dominsqu/6", dict(six, credits=dict(six["credits"], lower_bound=None)))
        self.assertIn("domino in square, n = 6 has a packing on file with 3.95+", problems(self.data)[0])


class Published(unittest.TestCase):
    """The records of the site, checked in another way than they are computed."""

    @classmethod
    def setUpClass(cls):
        cls.records = load(ROOT / "data")

    def test_nothing_is_missing_nor_added(self):
        self.assertEqual([name_of(case_of(key)) for key in carry(self.records, n_max(ROOT / "data"))], [])

    def test_each_one_follows_from_its_proof(self):
        ones = {**ONE, **{(part, piece, k): "1" for piece, parts in CUTS.items() for part, k in parts.items()}}

        def leads(at, through, to):
            """Do m pieces P in C, cut or put together by these packings, become the case "to"?"""
            if not through:
                return at[:2] == to[:2] and at[2] <= to[2]
            (p, c, m), (inside, around, k), rest = at, through[0], through[1:]
            fewer = -(-m // k)
            return (inside == p and leads((around, c, fewer), rest, to)) or (around == c and leads((p, inside, fewer), rest, to))

        seen = 0
        for key, r in self.records.items():
            best = r.get("best", {})
            proved, bound = best.get("proved") or {}, r["credits"]["lower_bound"] or {}
            for credit, value in ((proved, best.get("value")), (bound, bound.get("value"))):
                if "from" not in credit:
                    continue
                seen += 1
                origin, through = self.records[key_of(credit["from"])], [key_of(c) for c in credit.get("through", [])]
                self.assertTrue(leads(key_of(credit["from"]), through, key), key)
                own, below = origin.get("best", {}).get("proved") or {}, origin["credits"]["lower_bound"] or {}
                known = below["value"] if below else origin["best"]["value"]
                if not (below or is_exact(known)):  # the optimum may be below a decimal value
                    known = known_digits(origin["best"])[:-1]
                self.assertEqual((credit["name"], "from" in (own or below)), ((own or below)["name"], False), key)
                sizes = [self.records[s]["best"]["value"] if s in self.records else ones[s] for s in through]
                if credit["from"]["container"] in FREE:  # its value is an area, those of the other containers are lengths
                    sizes = [size for s, size in zip([key] + through, [value] + sizes) for _ in range(1 if s[1] in FREE else 2)]
                    value, sizes = sizes[0], sizes[1:]
                product = "*".join([value] + ["(%s)" % s for s in sizes if s != "1"]) if set(sizes) <= {"1"} else "*".join("(%s)" % s for s in [value] + sizes)
                self.assertIn(compare_values(product, known), (0,) if credit is proved else (-1, 0), key)
                if credit is bound:
                    value = bound["value"]
                    self.assertTrue(not best or compare_values(value, best["value"]) == -1, key)
                    self.assertGreater(float(value_interval(value)[0]), area_side(r["case"]) + 1e-6, key)
        self.assertGreater(seen, 800)


if __name__ == "__main__":
    unittest.main()
