import copy
import json
import os
import unittest

from packing_verify.__main__ import check_file, files_under
from packing_verify.records import check_record, check_submission, compare_values

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, "data")


def load(family, n):
    with open(os.path.join(DATA, "records", family, "%d.json" % n), encoding="utf-8") as f:
        return json.load(f)


class DataFiles(unittest.TestCase):
    def test_every_data_file_is_valid(self):
        files = list(files_under([DATA]))
        self.assertGreaterEqual(len(files), 301)
        for path in files:
            rep, _ = check_file(path)
            self.assertTrue(rep.ok, (path, rep.errors))

    def test_one_record_per_case(self):
        with open(os.path.join(DATA, "families.json"), encoding="utf-8") as f:
            fams = json.load(f)["families"]
        for fam in fams:
            for n in range(1, fam["n_max"] + 1):
                rec = load(fam["id"], n)
                self.assertEqual(rec["case"], {"piece": fam["piece"], "container": fam["container"], "n": n})
            logo = load(fam["id"], fam["logo_n"])
            self.assertIn("certificate", logo["best"], fam["id"])
            self.assertTrue(5 <= fam["logo_n"] <= 15)


class Mutations(unittest.TestCase):
    def test_published_value_must_match(self):
        rec = load("dominoes-in-square", 5)
        bad = copy.deepcopy(rec)
        bad["best"]["published"] = "3.76777+"
        self.assertFalse(check_record(bad).ok)

    def test_certificate_cannot_beat_its_value(self):
        rec = load("dominoes-in-square", 8)
        bad = copy.deepcopy(rec)
        bad["best"]["value"] = "4-0.000000000001"
        self.assertFalse(check_record(bad).ok)

    def test_certificate_must_match_truncated_value(self):
        rec = load("triangles-in-square", 25)
        bad = copy.deepcopy(rec)
        bad["best"]["value"] = "3.536+"
        self.assertFalse(check_record(bad).ok)

    def test_invalid_certificate_makes_the_record_invalid(self):
        rec = load("tans-in-square", 8)
        bad = copy.deepcopy(rec)
        bad["best"]["certificate"]["placements"][0]["x"] = "1/2+0.000000000001"
        self.assertFalse(check_record(bad).ok)

    def test_history_cannot_be_better(self):
        rec = load("dominoes-in-square", 27)
        bad = copy.deepcopy(rec)
        bad["history"][0]["value"] = "7.90000+"
        self.assertFalse(check_record(bad).ok)

    def test_entry_fields(self):
        rec = load("tans-in-square", 5)
        for key, value in (("status", "maybe"), ("holder", None), ("date", "2026-13"), ("sources", [])):
            bad = copy.deepcopy(rec)
            bad["best"][key] = value
            self.assertFalse(check_record(bad).ok, key)
        bad = copy.deepcopy(rec)
        bad["credits"]["fastest_proof"] = None
        self.assertFalse(check_record(bad).ok)

    def test_compare_values(self):
        self.assertEqual(compare_values("7.95092+", "1/0.126145484"), 1)
        self.assertEqual(compare_values("2", "2"), 0)
        self.assertEqual(compare_values("sqrt(2)", "1.414+"), None)  # same digits: cannot tell
        self.assertEqual(compare_values("1.413+", "sqrt(2)"), -1)


class Submissions(unittest.TestCase):
    def test_submission(self):
        rec = load("l-trominoes-in-square", 23)
        sub = {"format": "packing-arena-submission-1", "case": rec["case"], "certificate": rec["best"]["certificate"]}
        rep, side = check_submission(sub)
        self.assertTrue(rep.ok, rep.errors)
        self.assertAlmostEqual(float(side), 8.909307437, places=8)
        sub["certificate"] = dict(sub["certificate"], side="0.99999")
        rep, side = check_submission(sub)
        self.assertFalse(rep.ok)
        self.assertIsNone(side)


if __name__ == "__main__":
    unittest.main()
