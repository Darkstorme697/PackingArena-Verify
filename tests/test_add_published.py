"""tools/add_published.py: the packings of another site, whatever was sent here in the meantime."""

import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))

import add_published  # noqa: E402
from packing_verify.records import check_record  # noqa: E402

PAGE = "https://www.packomania.com/cci/cci%d.html"
# Two circles side by side, in a circle of radius 2, or of a hair more.
TWO = {"side": "2", "placements": [{"x": "-1", "y": "0"}, {"x": "1", "y": "0"}]}
LOOSE = {"side": "2.000000000003", "placements": [{"x": "-1.000000000001", "y": "0"}, {"x": "1.000000000001", "y": "0"}]}
WORSE = {"side": "2.1", "placements": [{"x": "-1.05", "y": "0"}, {"x": "1.05", "y": "0"}]}
CREDITS = {"first_lean_proof": None, "best_proof": None, "lower_bound": None}


class Published(unittest.TestCase):
    def setUp(self):
        self.data = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.data)
        family = {"id": "cirincir", "piece": "circle", "container": "circle", "logo_n": 2, "links": {}}
        (self.data / "records" / "cirincir").mkdir(parents=True)
        (self.data / "families.json").write_text(json.dumps({"format": "packing-arena-families-1", "n_max": 1000, "families": [family]}), encoding="utf-8")

    def path(self, n=2):
        return self.data / "records" / "cirincir" / ("%d.json" % n)

    def sent(self, certificate):
        """A record made from a deposit."""
        case = {"piece": "circle", "container": "circle", "n": 2}
        best = {"value": certificate["side"], "found": {"name": "Ada", "date": "2026-12-26", "ai": True}, "sources": [{"name": "Packing Arena", "id": "deposit-1"}], "certificate": certificate}
        record = {"format": "packing-arena-record-1", "case": case, "best": best, "credits": CREDITS}
        self.assertEqual(check_record(record).errors, [])
        self.path().write_text(json.dumps(record), encoding="utf-8")

    def add(self, value="2.00000000+", n=2, certificate=None, page=PAGE, name="Bob"):
        table, coordinates = self.data / "2026-12-26.tsv", self.data / "coordinates.json"
        table.write_text("# table\ncirincir\t%d\t%s\t%s\t1998\tDiscrete Mathematics\thttps://doi.org/10.1/x\t%s\n" % (n, value, name, page % n), encoding="utf-8")
        coordinates.write_text(json.dumps({"cirincir/%d" % n: certificate} if certificate else {}), encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()) as said:
            add_published.main([str(table), "--coordinates", str(coordinates), "--data", str(self.data)])
        record = json.loads(self.path(n).read_text(encoding="utf-8"))
        self.assertEqual(check_record(record).errors, [])
        return record["best"], said.getvalue()

    def test_a_value_alone_opens_a_record(self):
        best, said = self.add("33.94244481+", 900)
        self.assertEqual((best["value"], best["found"]["name"], best["found"]["date"]), ("33.94244481+", "Bob", "1998"))
        self.assertEqual(best["sources"], [{"name": "Packomania", "url": PAGE % 900, "accessed": "2026-12-26"}])
        self.assertIn("'new': 1", said)
        self.assertIn("'there': 1", self.add("33.94244481+", 900)[1])

    def test_nobody_is_named_when_the_source_does_not(self):
        best, said = self.add(name="")
        self.assertEqual((best["value"], best["unnamed"], "found" in best), ("2.00000000+", True, False))
        self.assertIn("'there': 1", self.add(name="")[1])
        self.assertEqual(self.add()[0]["found"]["name"], "Bob")
        self.sent(LOOSE)
        self.assertEqual(self.add(name="")[0]["found"]["name"], "Ada")

    def test_a_larger_record_gives_way(self):
        self.sent(WORSE)
        best, said = self.add()
        self.assertEqual((best["value"], best["found"]["name"], "certificate" in best), ("2.00000000+", "Bob", False))
        self.assertIn("2.1 by Ada, better", said)

    def test_the_same_value_goes_to_the_first_who_published_it(self):
        self.sent(LOOSE)
        for coordinates in (None, dict(LOOSE, credit={"name": "MinMax Arena"})):
            best, _ = self.add(certificate=coordinates)
            self.assertEqual((best["value"], best["published"], best["found"]["name"]), ("2.000000000003", "2.00000000+", "Bob"))
            self.assertEqual(best["certificate"]["credit"], {"name": "Ada", "ai": True, "sources": [{"name": "Packing Arena", "id": "deposit-1"}]})

    def test_a_table_that_was_put_right(self):
        self.add("33.94244481+", 900)
        best, said = self.add("33.9424448+", 900)
        self.assertEqual(best["value"], "33.9424448+")
        self.assertIn("'same': 1", said)
        self.sent(LOOSE)
        self.add()
        self.assertEqual(self.add("2.0000000+", name="Bob Hope")[0]["found"]["name"], "Bob Hope")
        best, _ = self.add("2.0000000+", name="Bob Hope")
        self.assertEqual((best["published"], best["certificate"]["credit"]["name"]), ("2.0000000+", "Ada"))

    def test_an_obvious_packing_gives_way_to_a_smaller_one_only(self):
        self.sent(WORSE)
        record = json.loads(self.path().read_text(encoding="utf-8"))
        del record["best"]["found"]
        record["best"]["trivial"] = True
        self.path().write_text(json.dumps(record), encoding="utf-8")
        with self.assertRaisesRegex(SystemExit, "a person must look"):
            self.add("2.10000000+")
        best, said = self.add()
        self.assertEqual((best["value"], best["found"]["name"], best.get("trivial")), ("2.00000000+", "Bob", None))
        self.assertIn("'better': 1", said)

    def test_a_smaller_record_stays(self):
        self.sent(TWO)
        best, said = self.add("2.00000001+")
        self.assertEqual((best["value"], best["found"]["name"]), ("2", "Ada"))
        self.assertIn("'smaller': 1", said)

    def test_the_coordinates_of_the_source(self):
        best, _ = self.add(certificate=dict(LOOSE, credit={"name": "MinMax Arena", "sources": [{"name": "MinMax Arena", "url": "https://minmaxarena.com/x/p02-n2-v1"}]}))
        self.assertEqual((best["value"], best["published"], best["certificate"]["credit"]["name"], best["note"]), ("2.000000000003", "2.00000000+", "MinMax Arena", add_published.NOTE))
        # Found and sent by the same person: the value is the one of the coordinates.
        self.path().unlink()
        page = "https://minmaxarena.com/x/p02-n%d-v1"
        best, _ = self.add("", certificate=dict(LOOSE, credit={"name": "MinMax Arena", "sources": [{"name": "MinMax Arena", "url": page % 2}]}), page=page)
        self.assertEqual((best["value"], "published" in best, "credit" in best["certificate"]), ("2.000000000003", False, False))
        self.assertEqual(best["sources"], [{"name": "MinMax Arena", "url": page % 2, "id": "p02-n2-v1", "license": "CC BY 4.0", "accessed": "2026-12-26"}])


if __name__ == "__main__":
    unittest.main()
