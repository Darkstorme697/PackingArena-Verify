import copy
import json
import os
import unittest
from pathlib import Path

from packing_verify import rows, store
from packing_verify.records import _area, check_families, check_record, check_submission, compare_values, fills, is_exact, is_name, record_path
from packing_verify.shapes import CONTAINERS, SHAPES

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, "data")

SOURCES = [{"name": "arxiv.org", "url": "https://arxiv.org/abs/2601.00001"}]


def load(family, n):
    return store.read(Path(DATA, "records", family, "%d.json" % n))


class DataFiles(unittest.TestCase):
    # python -m packing_verify data checks each file.
    def test_one_record_per_case(self):
        with open(os.path.join(DATA, "families.json"), encoding="utf-8") as f:
            doc = json.load(f)
        folders = set(os.listdir(os.path.join(DATA, "records")))
        self.assertLessEqual(folders, {fam["id"] for fam in doc["families"]})
        self.assertEqual({(fam["piece"], fam["container"]) for fam in doc["families"]}, {(p, c) for p in SHAPES for c in CONTAINERS})
        for fam in doc["families"]:
            for name in os.listdir(os.path.join(DATA, "records", fam["id"])) if fam["id"] in folders else ():
                n = int(name[:-len(".json")])
                self.assertTrue(1 <= n <= doc["n_max"])
                rec = load(fam["id"], n)
                self.assertEqual(rec["case"], {"piece": fam["piece"], "container": fam["container"], "n": n})
            logo = rows.on_file(DATA, {"piece": fam["piece"], "container": fam["container"], "n": fam["logo_n"]})
            self.assertIn("certificate", logo["best"], fam["id"])

    def test_record_path(self):
        data = Path(DATA)
        for piece, container, n, path in (("tan", "square", 8, "taninsqu/8.json"), ("square", "triangle", 1000, "squintri/1000.json"),
                                          ("tan", "square", 1001, None), ("tan", "ellipse", 8, None)):
            found = record_path(data, {"piece": piece, "container": container, "n": n})
            self.assertEqual(found, path and data / "records" / path)

    def test_range_of_the_families_file(self):
        for n_max, ok in ((1000, True), (1, True), (0, False), (2001, False), (True, False), ("50", False), (None, False)):
            self.assertEqual(check_families({"format": "packing-arena-families-1", "n_max": n_max, "families": []}).ok, ok, n_max)


class Mutations(unittest.TestCase):
    def test_published_value_must_match(self):
        rec = load("dominsqu", 5)
        bad = copy.deepcopy(rec)
        bad["best"]["published"] = "3.76777+"
        self.assertFalse(check_record(bad).ok)

    def test_certificate_cannot_beat_its_value(self):
        rec = load("dominsqu", 8)
        bad = copy.deepcopy(rec)
        bad["best"]["value"] = "4-0.000000000001"
        self.assertFalse(check_record(bad).ok)

    def test_a_decimal_value_is_the_side_of_its_coordinates(self):
        rec = load("triinsqu", 25)
        side, digits = rec["best"]["certificate"]["side"], rec["best"]["published"]
        self.assertEqual((rec["best"]["value"], digits[-1]), (side, "+"))
        for changes, ok in (({}, True), ({"value": side + "0"}, True), ({"value": digits}, False), ({"value": digits, "published": None}, False),
                            ({"value": side + "1"}, False), ({"value": side[:-1]}, False), ({"certificate": None}, False),
                            ({"value": digits, "published": None, "certificate": None}, True), ({"published": side}, False), ({"published": "3.536+"}, False)):
            best = {k: v for k, v in dict(rec["best"], **changes).items() if v is not None}
            self.assertEqual(check_record(dict(rec, best=best)).ok, ok, changes)

    def test_invalid_certificate_makes_the_record_invalid(self):
        rec = load("taninsqu", 8)
        bad = copy.deepcopy(rec)
        bad["best"]["certificate"]["placements"][0]["x"] = "1/2+0.000000000001"
        self.assertFalse(check_record(bad).ok)

    def test_no_older_values(self):
        self.assertIn("unknown keys: history", check_record(dict(load("dominsqu", 27), history=[])).errors[0])

    def test_entry_fields(self):
        rec = load("taninsqu", 5)
        for key, value in (("found", None), ("found", "Ada"), ("found", {"date": "2026"}), ("found", {"name": "Ada", "date": "2026-13"}),
                           ("found", {"name": "Ada", "ai": False}), ("found", {"name": "Ada", "ai": "Claude"}), ("proved", {"name": "Ada", "ai": False}),
                           ("proved", {"name": ""}), ("trivial", False), ("trivial", True), ("status", "found"), ("sources", [])):
            bad = copy.deepcopy(rec)
            bad["best"][key] = value
            self.assertFalse(check_record(bad).ok, (key, value))
        bad = copy.deepcopy(rec)
        bad["credits"]["fastest_proof"] = None
        self.assertFalse(check_record(bad).ok)
        bad = copy.deepcopy(rec)
        bad["best"]["sources"][0]["link"] = "https://arxiv.org"
        self.assertIn("unknown keys: link", check_record(bad).errors[0])

    def test_names(self):
        for name in ("Ada", "A", "Paul Erd\u0151s", "\u0639\u0644\u06cc\u200c\u0631\u0636\u0627", "\u738b", "\U0001f469\u200d\U0001f52c", "42", "O'Neil & co."):
            self.assertTrue(is_name(name), ascii(name))
        for name in (None, 1, [], {}, "", " ", "\u00a0", "\u200b\u2060", "\u200d", "\u3164", "\u2800", "\u0301", "\u202eeve", "Ada\u202c", "\u2066Ada\u2069", "a\u2028b",
                     "Ada\nEve", "Ada\x1b[2J", "Ada\x85", "Ada\ufeff", "A\u00adda", "\ud800", "\ue000", "A" + 5 * "\u0301"):
            self.assertFalse(is_name(name), ascii(name))
        self.assertTrue(is_name("A" + 4 * "\u0301" + "b" + 4 * "\u0301"))
        rec = load("dominsqu", 27)
        rec["best"]["found"]["name"] = "Ada\u202e"
        self.assertEqual(check_record(rec).errors, ["best found: a credit is an object with a name, on one line and without hidden characters"])

    def test_exact_or_decimal(self):
        for value in ("6", "27/8", "9929/2500", "2+5*sqrt(2)/4", "1/123456", "3000000/1000000", "2*sin(pi/7)/1000000", "1/0", "?"):
            self.assertTrue(is_exact(value), value)
        for value in ("3.5", "1/0.126145484", "3.5+", "8444249301319681/281474976710656", "1 / 1234567", "+3000001/1000000",
                      "(3000001)/(1000000)", "3+1/1000000", "3000001/1000/1000", "3/(1000000/1000001)", "sqrt(1/4)/1000001"):
            self.assertFalse(is_exact(value), value)

    def test_a_value_is_positive(self):
        rec = load("squincir", 13)
        for value in ("0", "-13", "sqrt(2)-sqrt(2)-13", "sqrt(2)-sqrt(2)"):
            errors = check_record(dict(rec, best=dict(rec["best"], value=value))).errors
            self.assertIn("best: value: it must be positive", errors, value)

    def test_a_best_proof_needs_a_first_one(self):
        rec = load("squinsqu", 17)
        self.assertEqual((rec["best"]["proved"]["name"], rec["credits"]["best_proof"]["name"]), ("Marc Leonard Overbeck", "DrTorkal"))
        del rec["best"]["proved"]
        self.assertEqual(check_record(rec).errors, ["credits best_proof: the best entry does not say who proved it optimal"])

    def test_who_found_and_who_proved(self):
        ada, eve = {"name": "Ada", "date": "2026-12"}, {"name": "Eve", "sources": SOURCES}
        rec = load("taninsqu", 5)
        del rec["best"]["found"]
        for people, ok in (({"found": ada}, True), ({"found": ada, "proved": ada}, False), ({"found": {**ada, "ai": True}}, True), ({"found": ada, "proved": eve}, True), ({"proved": eve}, True), ({"proved": {**eve, "ai": True}}, True), ({"trivial": True}, True),
                           ({"trivial": True, "proved": eve}, True), ({"trivial": True, "found": ada}, False), ({}, False)):
            self.assertEqual(check_record(dict(rec, best=dict(rec["best"], **people))).ok, ok, people)

    def test_pieces_that_fill_the_container(self):
        for family, n, full in (("squinsqu", 4, True), ("squinsqu", 5, False), ("squinsqu", 30, False), ("dominsqu", 18, True),
                                ("triinhex", 6, True), ("cirincir", 1, True), ("cirincir", 7, False)):
            rec = load(family, n)
            self.assertEqual("fills" in rec["best"], full, (family, n))
            self.assertTrue(check_record(rec).ok)
            if full:
                del rec["best"]["fills"]
            else:
                rec["best"]["fills"] = True
            self.assertFalse(check_record(rec).ok, (family, n))
        for piece, container, n, value, full in (("tan", "square", 2, "1", True), ("square", "tan", 2, "2", True), ("l-tromino", "domino", 6, "3", True),
                                                 ("hexagon", "triangle", 1, "sqrt(6)", True), ("circle", "square", 4, "2", False),
                                                 ("square", "square", 2, "sqrt(2)", True), ("square", "square", 2, "1.41421+", False),
                                                 # One piece alone: a circle in a container, or a piece in a circle.
                                                 ("circle", "l-tromino", 1, "(2+sqrt(2))/2", True), ("circle", "l-tromino", 2, "2", False),
                                                 ("circle", "heptagon", 1, "8*sin(pi/7)+8*sin(pi/7)*cos(pi/7)-16*sin(pi/7)*cos(pi/7)*cos(pi/7)", True),
                                                 ("heptagon", "circle", 1, "2*sin(pi/7)/7+4*sin(pi/7)*cos(pi/7)/7+16*sin(pi/7)*cos(pi/7)*cos(pi/7)/7", True),
                                                 ("triangle", "circle", 1, "1/sqrt(3)", True), ("circle", "circle", 1, "1", True),
                                                 # A free container: only what has its area.
                                                 ("circle", "any-ellipse", 1, "1", True), ("circle", "any-ellipse", 2, "3*sqrt(3)/2", False), ("semicircle", "any-ellipse", 2, "1", True),
                                                 ("quarter-circle", "any-ellipse", 4, "1", True), ("semicircle", "any-ellipse", 1, "1", False), ("tan", "any-triangle", 2, "1", True),
                                                 ("square", "any-triangle", 1, "1", True), ("triangle", "any-triangle", 4, "sqrt(3)", True), ("tan", "any-ellipse", 1, "1/2", False),
                                                 ("circle", "square", 1, "2.1", False), ("pentagon", "square", 1, "(3*sqrt(2)+sqrt(10)+2*sqrt(5+sqrt(5)))/8", False)):
            self.assertIs(fills({"piece": piece, "container": container, "n": n}, value), full, (piece, container, n))

    def test_credits(self):
        rec = load("dominsqu", 27)  # 7.927354698427; 1000000000/126145485 = 7.9273546730...
        for slot, credit, ok in (
                ("first_lean_proof", {"name": "Ada"}, False), ("first_lean_proof", {"name": "Ada", "sources": [{"name": "A book"}]}, False), ("first_lean_proof", {"name": "Ada", "sources": SOURCES}, True), ("first_lean_proof", None, True),
                ("first_lean_proof", {"name": " "}, False), ("first_lean_proof", {"sources": SOURCES}, False), ("first_lean_proof", "Ada", False),
                ("first_lean_proof", {"name": "Ada", "value": "7"}, False), ("regularization", {"name": "Ada"}, False), ("best_proof", {"name": "Ada", "url": "https://arxiv.org"}, False),
                ("first_lean_proof", {"name": "Ada", "sources": {}}, False), ("first_lean_proof", {"name": "Ada", "sources": [{"url": "https://arxiv.org"}]}, False),
                ("first_lean_proof", {"name": "Ada", "sources": [{"name": "x", "url": "http://arxiv.org"}]}, False),
                ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": "15/2"}, True), ("lower_bound", {"name": "Ada"}, False),
                ("lower_bound", {"name": "Ada", "value": "15/2"}, False), ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": 7}, False),
                ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": "7.9+"}, False), ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": "7", "bound": "7"}, False),
                ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": "1000000000/126145485"}, True), ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": "7.92735473590160389730"}, False),
                ("lower_bound", {"name": "Ada", "sources": SOURCES, "value": "1" + "0" * 40 + "*sqrt(2)-14142135623730950488016887242096980785689"}, False)):
            new = copy.deepcopy(rec)
            new["credits"][slot] = credit
            self.assertEqual(check_record(new).ok, ok, (slot, credit, check_record(new).errors))

    def test_lower_bound_against_the_packing_on_file(self):
        rec = load("dominsqu", 27)
        for bound, ok in (("7.927", True), (rec["best"]["value"], True), ("7.92735474", False), ("7.95", False)):
            rec["credits"]["lower_bound"] = {"name": "Ada", "sources": SOURCES, "value": bound}
            self.assertEqual(check_record(rec).ok, ok, (bound, check_record(rec).errors))
        rec["best"].update(value=rec["best"].pop("published", "7.9+"))
        del rec["best"]["certificate"]
        for bound, ok in ((rec["best"]["value"][:-1], True), ("8", False)):
            rec["credits"]["lower_bound"] = {"name": "Ada", "sources": SOURCES, "value": bound}
            self.assertEqual(check_record(rec).ok, ok, (bound, check_record(rec).errors))

    def test_a_lower_bound_says_more_than_the_areas(self):
        rec = load("squintri", 7)  # 28 / sqrt(3) = 4.0206725...²
        rec["best"]["trivial"] = rec["best"].pop("proved") is not None
        for bound, ok in (("sqrt(28/sqrt(3))", False), ("4", False), ("4.020673", False), ("4.020674", True), ("5", True)):
            rec["credits"]["lower_bound"] = {"name": "Ada", "sources": SOURCES, "value": bound}
            self.assertEqual(check_record(rec).errors, [] if ok else ["credits lower_bound: the areas alone give this bound"], bound)
        rec["best"]["proved"] = {"name": "Eve", "sources": SOURCES}
        self.assertEqual(check_record(rec).errors, ["credits lower_bound: the best entry is proved optimal: a bound says nothing more"])

    def test_certificate_credit_is_checked_like_the_others(self):
        rec = load("taninsqu", 8)
        for credit, ok in (({"name": "Ada"}, True), ({"name": ""}, False), ({"name": "Ada", "sources": 5}, False), ({"name": "Ada", "value": "2"}, False)):
            new = copy.deepcopy(rec)
            new["best"]["certificate"]["credit"] = credit
            self.assertEqual(check_record(new).ok, ok, credit)

    def test_compare_values(self):
        self.assertEqual(compare_values("7.95092+", "1/0.126145484"), 1)
        self.assertEqual(compare_values("2", "2"), 0)
        self.assertEqual(compare_values("sqrt(2)", "1.414+"), None)  # same digits: cannot tell
        self.assertEqual(compare_values("1.413+", "sqrt(2)"), -1)
        self.assertEqual(compare_values("1.415+", "sqrt(2)"), 1)
        self.assertEqual(compare_values("sqrt(8)", "2*sqrt(2)"), 0)
        self.assertEqual(compare_values("sqrt(8)+0." + "0" * 80 + "1", "2*sqrt(2)"), 1)
        self.assertEqual(compare_values("sqrt(6)/sqrt(3)", "sqrt(2)"), 0)
        self.assertEqual(compare_values("sqrt(11)+sqrt(2)", "4.74"), -1)  # sqrt(11) is in no field
        self.assertEqual(compare_values("sqrt(11)", "sqrt(44)/2"), 0)  # but its square is
        self.assertEqual(compare_values("1+sqrt(11)", "1+sqrt(44)/2"), None)
        self.assertEqual(compare_values("-sqrt(11)", "sqrt(11)"), -1)


class Submissions(unittest.TestCase):
    def test_submission(self):
        rec = load("linsqu", 23)
        sub = {"format": "packing-arena-submission-1", "case": rec["case"], "certificate": rec["best"]["certificate"]}
        rep, side = check_submission(sub)
        self.assertTrue(rep.ok, rep.errors)
        self.assertAlmostEqual(side, 14 / 3 + 3 * 2 ** 0.5, places=12)
        sub["certificate"] = dict(sub["certificate"], side="8.9093")
        rep, side = check_submission(sub)
        self.assertFalse(rep.ok)
        self.assertIsNone(side)

    def test_a_container_that_is_far_too_large(self):
        for shape, area in {"tan": 0.5, "square": 1, "domino": 2, "l-tromino": 3, "t-tetromino": 4, "x-pentomino": 5, "circle": 3.14159265, "triangle": 0.43301270,
                            "pentagon": 1.72047740, "hexagon": 2.59807621, "heptagon": 3.63391244, "octagon": 4.82842712}.items():
            self.assertAlmostEqual(_area(shape), area, places=7)
        # One domino, of area 2, at the bottom left: at most an area of 20.
        for side, ok in (("4.472135", True), ("4.472137", False), ("1000000", False)):
            rep, found = check_submission({"format": "packing-arena-submission-1", "case": {"piece": "domino", "container": "square", "n": 1},
                                           "certificate": {"side": side, "placements": [{"x": "1", "y": "1/2"}]}})
            self.assertEqual((rep.ok, found is None), (ok, not ok), side)
            self.assertEqual([] if ok else ["certificate: the container has more than 10 times the area of the pieces: send a tighter packing"], rep.errors)

    def test_a_free_container_that_is_far_too_large(self):
        # One domino in a right triangle, of area 20 at most.
        for side, ok in (("20", True), ("20.000001", False)):
            rep, _side = check_submission({"format": "packing-arena-submission-1", "case": {"piece": "domino", "container": "any-triangle", "n": 1},
                                           "certificate": {"side": side, "base": "8", "foot": "0", "placements": [{"x": "1", "y": "1/2"}]}})
            self.assertEqual(rep.ok, ok, rep.errors)

    def test_tightened_changes_nothing_to_the_check(self):
        one = {"format": "packing-arena-submission-1", "case": {"piece": "square", "container": "square", "n": 1},
               "certificate": {"side": "1", "placements": [{"x": "1/2", "y": "1/2"}]}}
        self.assertTrue(check_submission(dict(one, tightened=True))[0].ok)
        for value in (False, None, 1, "yes"):
            self.assertEqual(["tightened is true or left out"], [e.split(": ")[-1] for e in check_submission(dict(one, tightened=value))[0].errors], value)
        outside = dict(one, tightened=True, certificate={"side": "1", "placements": [{"x": "0.500001", "y": "1/2"}]})
        self.assertFalse(check_submission(outside)[0].ok)

    def test_texts_of_a_submission(self):
        one = {"side": "1", "placements": [{"x": "1/2", "y": "1/2"}]}
        base = {"format": "packing-arena-submission-1", "case": {"piece": "square", "container": "square", "n": 1}}
        good = {"name": "Ada", "sources": [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}]}
        self.assertTrue(check_submission(dict(base, comment="c", certificate=dict(one, note="n", credit=good)))[0].ok)
        for side, unit, error in (("(" * 40 + "1" + ")" * 40, "1", None), ("(" * 50 + "1" + ")" * 50, "1.0", None), ("(" * 50 + "1" + ")" * 50, "2/2", "nested"),
                                  ("1." + "0" * 1500, "1", "at most 200 characters")):
            errors = check_submission(dict(base, certificate=dict(one, side=side, unit=unit)))[0].errors
            self.assertEqual([error in e for e in errors] if error else errors, [True] if error else [], (side[:60], errors))
        for bad in (None, 5, [], {}, [[[]]]):
            for sub in (dict(base, comment=bad, certificate=one), dict(base, certificate=dict(one, note=bad)), dict(base, certificate=dict(one, credit=bad))):
                rep, side = check_submission(sub)
                self.assertEqual((rep.ok, side, len(rep.errors)), (False, None, 1), sub)


if __name__ == "__main__":
    unittest.main()
