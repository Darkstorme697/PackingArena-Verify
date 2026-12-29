"""The packings in rows: how they are found, written, read, and how a record takes their place."""

import io
import json
import re
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import add_deposit  # noqa: E402
import obvious_packings  # noqa: E402
from packing_verify import carry, row_search, rows, store  # noqa: E402
from packing_verify.files import check_file, files_under  # noqa: E402
from packing_verify.numbers import FIELDS  # noqa: E402
from packing_verify.records import MAX_FILE_BYTES, SUBMISSION_FORMAT, check_record, value_interval  # noqa: E402
from packing_verify.row_search import descend, frames, knows, least, search, settle, written  # noqa: E402
from packing_verify.verify import check_certificate  # noqa: E402

CONVEX = ("circle", "triangle", "square", "pentagon", "hexagon", "heptagon", "octagon", "tan", "domino")
CASE = {"piece": "domino", "container": "circle", "n": 9}


def packing(piece, container, n, found=None):
    return written(piece, container, n, (found or search(piece, container, n))[n])


class Search(unittest.TestCase):
    def test_all_of_them_are_packings_and_grow_with_n(self):
        for piece in row_search.HEIGHTS:
            for container in CONVEX:
                self.assertTrue(knows(piece, container))
                found = settle(piece, container, least(descend(piece, container, 9, frame, k) for frame in frames(container) for k in (0, 3)))
                sizes = [size for size, *_where in found[1:]]
                self.assertEqual(sizes, sorted(sizes))
                for n in (1, 5, 9):
                    certificate = rows.certificate(packing(piece, container, n, found))
                    result = check_certificate({"piece": piece, "container": container, "n": n}, certificate)
                    self.assertTrue(result.valid, (piece, container, n, result.errors))
                    self.assertAlmostEqual(result.side, found[n][0], 9)

    def test_the_size_is_exact_where_it_can_be(self):
        for piece, container, n, side in (("square", "circle", 52, "2*sqrt(5)"), ("square", "circle", 61, "3*sqrt(10)/2"), ("square", "hexagon", 61, "3*sqrt(3)"),
                                          ("domino", "circle", 20, "sqrt(65)/2"), ("l-tromino", "octagon", 57, "-15+15*sqrt(2)"), ("triangle", "triangle", 25, "5"), ("triangle", "circle", 24, "2")):
            self.assertEqual(packing(piece, container, n)["side"], side)

    def test_bands_hold_what_they_say(self):
        for piece in ("domino", "l-tromino", "t-tetromino"):
            for spans in (((0, 9), (0, 9)), ((2, 9), (0, 11)), ((3, 8), (1, 10), (0, 12))):
                n, places = row_search._band(piece, spans), row_search._band(piece, spans, True)
                cells = [(x + a, y + b) for x, y, k in places for a, b in row_search._turned(piece)[k][0]]
                self.assertEqual((len(places), len(cells)), (n, len(set(cells))))
                self.assertTrue(all(spans[y][0] <= x < spans[y][1] for x, y in cells))

    def test_numbers_are_written_in_short(self):
        field = FIELDS["Q(sqrt2,sqrt3)"]
        r2, r3 = field.sqrt(field(2)), field.sqrt(field(3))
        for x, text in ((field(0), "0"), (r2 / 2 - 3, "-3+sqrt(2)/2"), (r2 * r3 * 5 - r3, "-sqrt(3)+5*sqrt(6)"), (field(row_search.F(1, 8 * 10 ** 6)) - r2, "0.000000125-sqrt(2)")):
            self.assertEqual(row_search.text(x), text)


def side_of(text):
    return float(value_interval(text)[0])


class Files(unittest.TestCase):
    def test_a_piece_further_along_is_written_in_short(self):
        for x, k, along, text in (("-1", 2, "1", "1"), ("-1/2", 3, "1", "5/2"), ("-3+sqrt(3)/2", 3, "1", "sqrt(3)/2"), ("-0.375000000001", 2, "1", "1.624999999999"),
                                  ("sqrt(3)/6", 2, "1", "2+sqrt(3)/6"), ("-sqrt(3)/6", 2, "1", "2-sqrt(3)/6"), ("1", 2, "-sqrt(2)/2", "1-2*sqrt(2)/2"), ("1", 2, "0", "1"), ("1", 2, "(-1/2-sqrt(2)/2)", "1+2*(-1/2-sqrt(2)/2)"),
                                  ("-0.5", 1, "1", "0.5"), ("7", 0, "1", "7")):
            self.assertEqual(rows._moved(x, k, along), text)

    def folder(self):
        """The data of a family of 12 cases, with a record for 8 dominoes."""
        data = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (data / "records" / "domincir").mkdir(parents=True)
        (data / "families.json").write_text(json.dumps({"n_max": 12, "families": [{"id": "domincir", "piece": "domino", "container": "circle"}]}), encoding="utf-8")
        store.write({data / "records/domincir/8.json": rows.record_of({**CASE, "n": 8}, packing("domino", "circle", 8))})
        with redirect_stdout(io.StringIO()):
            self.assertEqual(obvious_packings.main(["--data", str(data), "--jobs", "2"]), 0)
        return data

    def deposit(self, data, certificate, n=9):
        path = data / "deposit.json"
        path.write_text(json.dumps({"id": 1, "created_at": "2026-12-25T00:00:00Z", "display_name": "Ada", "confirmed_names": [],
                                    "payload": {"format": SUBMISSION_FORMAT, "case": {**CASE, "n": n}, "certificate": certificate}}), encoding="utf-8")
        with redirect_stdout(io.StringIO()) as out:
            status = add_deposit.main([str(path), "--data", str(data)])
        path.unlink()
        return status, out.getvalue()

    def test_every_other_case_has_one_until_a_smaller_packing_comes(self):
        data = self.folder()
        file = data / "rows/domincir.json"
        self.assertEqual([p["n"] for p in json.loads(file.read_text(encoding="utf-8"))["packings"]], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])
        self.assertTrue(check_file(str(file)).ok)
        self.assertEqual(rows.problems(data), [])
        self.assertNotIn(str(file), list(files_under([str(data)])))
        self.assertEqual(list(files_under([str(file)])), [str(file)])

        before = rows.on_file(data, CASE)
        self.assertTrue(check_record(before).ok)
        same = before["best"]["certificate"]
        status, said = self.deposit(data, same)
        self.assertEqual(status, 1, said)
        self.assertFalse((data / "records/domincir/9.json").exists())
        larger = rows.on_file(data, {**CASE, "n": 12})["best"]["certificate"]
        status, said = self.deposit(data, dict(larger, placements=larger["placements"][:7]), 7)
        self.assertEqual(status, 1, said)
        self.assertIn("worse than", said)

    def test_a_smaller_one_takes_its_place_with_a_credit(self):
        data = self.folder()
        file = data / "rows/domincir.json"
        doc = json.loads(file.read_text(encoding="utf-8"))
        tight = next(p for p in doc["packings"] if p["n"] == 9)
        good = rows.certificate(tight)
        tight["side"] = "%d" % (side_of(tight["side"]) + 1)
        rows.write(file, doc)
        status, said = self.deposit(data, good)
        self.assertEqual(status, 0, said)
        new = rows.on_file(data, CASE)
        self.assertEqual((new["best"]["found"]["name"], "trivial" in new["best"]), ("Ada", False))
        # Its packing has left data/rows, and the other ones are as they were.
        known = {int(path.stem) for path in data.glob("records/domincir/*.json")}
        self.assertLess({8}, known)
        self.assertEqual(json.loads(file.read_text(encoding="utf-8")), dict(doc, packings=[p for p in doc["packings"] if p["n"] not in known]))
        self.assertEqual(rows.problems(data), [])

    def test_the_file_goes_with_its_last_packing(self):
        data = self.folder()
        file = data / "rows/domincir.json"
        left = [p["n"] for p in json.loads(file.read_text(encoding="utf-8"))["packings"]]
        for some in (left[1:], left[:1]):
            self.assertTrue(file.exists())
            store.write({data / ("records/domincir/%d.json" % n): rows.on_file(data, {**CASE, "n": n}) for n in some})
            self.assertEqual(rows.problems(data), [])
        self.assertFalse(file.exists())

    def test_a_proof_about_another_case_finds_the_packing(self):
        """18 squares are 9 dominoes: a bound comes with the packing in rows, and proves it when it has its size."""
        data = self.folder()
        packing, squares = rows.on_file(data, CASE), {"piece": "square", "container": "circle", "n": 18}
        for value, proved in ((packing["best"]["value"], True), ("5/2", False)):
            credits = {"first_lean_proof": None, "best_proof": None, "lower_bound": {"name": "B", "date": "2003", "sources": [{"name": "B", "url": "https://b.org"}], "value": value}}
            record = {"format": "packing-arena-record-1", "case": squares, "credits": credits}
            records = {carry.key_of(squares): record}
            new = carry.carry(records, 9, rows.of(data))
            nine = new[carry.key_of(CASE)]
            self.assertEqual({k: v for k, v in nine["best"].items() if k != "proved"}, packing["best"])
            self.assertEqual(("proved" in nine["best"], nine["credits"]["lower_bound"] is None), (proved, proved))
            # Once is enough.
            self.assertEqual(carry.carry({**records, **new}, 9, rows.of(data)), {})
        store.write({data / "records/domincir/9.json": {**packing, "credits": credits}})
        self.assertEqual(rows.problems(data), [])
        rows.write(data / "rows/domincir.json", {**json.loads((data / "rows/domincir.json").read_text(encoding="utf-8")), "packings": [{"n": 9, "side": "9", "rows": [["1", "1/2", 0, 9, 1]]}]})
        self.assertIn("a record too", rows.problems(data)[0])

    def test_a_wrong_file_is_refused(self):
        data = self.folder()
        file = data / "rows/domincir.json"
        doc = json.loads(file.read_text(encoding="utf-8"))
        for change, said in ((lambda d: d.update(piece="square"), "not the rows of a family"), (lambda d: d["packings"].reverse(), "in order"),
                             (lambda d: d["packings"][3]["rows"].pop(), "n pieces")):
            wrong = json.loads(json.dumps(doc))
            change(wrong)
            rows.write(file, wrong)
            self.assertIn(said, rows.problems(data)[0])
        wrong = json.loads(json.dumps(doc))
        wrong["packings"][4]["side"] = "1"
        rows.write(file, wrong)
        self.assertFalse(check_file(str(file)).ok)

    def test_a_file_may_be_larger_than_a_record(self):
        file = self.folder() / "rows/domincir.json"
        file.write_text(file.read_text(encoding="utf-8") + " " * MAX_FILE_BYTES, encoding="utf-8")
        self.assertTrue(check_file(str(file)).ok)
        with mock.patch.object(rows, "MAX_BYTES", MAX_FILE_BYTES):
            self.assertIn("larger than", check_file(str(file)).errors[0])
            self.assertIn("larger than", rows.problems(file.parents[1])[0])


if __name__ == "__main__":
    unittest.main()
