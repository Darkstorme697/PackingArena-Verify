"""The obvious packings: pieces of a regular tiling, as tight as they can be from the start."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import obvious_packings  # noqa: E402
from packing_verify.records import RECORD_FORMAT, check_record, write  # noqa: E402
from packing_verify.tilings import CONTAINERS, better, coordinates, layouts, tilings  # noqa: E402
from packing_verify.verify import check_certificate  # noqa: E402

PIECES = ("square", "domino", "l-tromino", "t-tetromino", "cross")
BOUND = {"name": "A", "value": "15"}


def record(piece, container, n, **best):
    return {"format": RECORD_FORMAT, "case": {"piece": piece, "container": container, "n": n},
            **({"best": best} if best else {}), "credits": {"first_lean_proof": None, "best_proof": None, "lower_bound": None if best else BOUND}}


class Tilings(unittest.TestCase):
    def test_all_of_them_are_packings_and_grow_with_n(self):
        for piece in PIECES:
            for container in CONTAINERS:
                found = layouts(piece, container, 6)
                sizes = [size for size, _where in found[1:]]
                self.assertEqual(sizes, sorted(sizes))
                for n in (1, 2, 5, 6):
                    case, certificate = {"piece": piece, "container": container, "n": n}, coordinates(piece, container, n, found[n][1])
                    result = check_certificate(case, certificate)
                    self.assertTrue(result.valid, (case, result.errors))
                    self.assertAlmostEqual(result.side, found[n][0], 9)

    def test_the_size_is_exact_and_needs_no_tightening(self):
        for piece, container, n, side in (("cross", "square", 9, "17*sqrt(5)/5"), ("cross", "square", 36, "32*sqrt(5)/5"), ("cross", "square", 40, "5*sqrt(10)"),
                                          ("domino", "tan", 55, "11*sqrt(2)"), ("t-tetromino", "tan", 36, "25*sqrt(2)/2"), ("square", "tan", 121, "23*sqrt(2)/2"),
                                          ("domino", "square", 225, "31*sqrt(2)/2"), ("square", "square", 100, "10"), ("square", "t-tetromino", 21, "8/3")):
            self.assertEqual(coordinates(piece, container, n, layouts(piece, container, n)[n][1])["side"], side)

    def test_the_tilings_cover_the_plane_once(self):
        for piece, area in zip(PIECES, (1, 2, 3, 4, 5)):
            self.assertTrue(tilings(piece))
            for w, _shift, h, pieces in tilings(piece):
                self.assertEqual(w * h, area * len(pieces))


class Records(unittest.TestCase):
    def folder(self, *records):
        data = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (data / "records" / "domintan").mkdir(parents=True)
        (data / "families.json").write_text(json.dumps({"n_max": 60, "families": [{"id": "domintan", "piece": "domino", "container": "tan"}]}), encoding="utf-8")
        for r in records:
            write(data / "records" / "domintan" / ("%d.json" % r["case"]["n"]), r)
        return data

    def test_a_record_with_no_packing_or_a_larger_one_gets_it(self):
        found = {"name": "B"}
        data = self.folder(record("domino", "tan", 53), record("domino", "tan", 54, value="15.5+", found=found, sources=[{"name": "B"}]),
                           record("domino", "tan", 55, value="16", found=found, sources=[{"name": "B"}]),
                           record("domino", "tan", 52, value="16", proved=found, sources=[{"name": "B"}]))
        new = {path.stem: r for path, r in better(data / "records" / "domintan", "domino", "tan")}
        self.assertEqual({n: r["best"]["value"] for n, r in new.items()}, {"53": "11*sqrt(2)", "55": "11*sqrt(2)"})
        for r in new.values():
            self.assertTrue(check_record(r).ok, check_record(r).errors)
            self.assertNotIn("found", r["best"])
        self.assertEqual(new["53"]["credits"]["lower_bound"], BOUND)

    def test_shapes_without_an_obvious_packing_are_left_alone(self):
        data = self.folder(record("domino", "tan", 53))
        for piece, container in (("circle", "square"), ("cross", "circle"), ("tan", "tan")):
            self.assertEqual(list(better(data / "records" / "domintan", piece, container)), [])

    def test_a_packing_of_more_pieces_is_one_of_fewer(self):
        found, where = {"name": "B", "date": "2020", "ai": True}, [{"name": "C"}]
        packing = coordinates("domino", "tan", 55, layouts("domino", "tan", 55)[55][1])
        data = self.folder(record("domino", "tan", 40), record("domino", "tan", 50, value="20", trivial=True, sources=where), record("domino", "tan", 55, value="11*sqrt(2)", found=found, sources=where, certificate=packing))
        new = {path.stem: r["best"] for path, r in better(data / "records" / "domintan", "circle", "tan")}  # no tiling of its own
        self.assertEqual({(n, b["value"], b["found"]["date"], b["found"]["ai"], b["found"]["sources"][0]["name"], len(b["certificate"]["placements"])) for n, b in new.items()},
                         {("50", "11*sqrt(2)", "2020", True, "C", 50)})  # 40 has none: this one would be too loose

    def test_the_tool_writes_them_once(self):
        data = self.folder(record("domino", "tan", 53))
        for lines in (1, 0):
            with redirect_stdout(io.StringIO()) as out:
                obvious_packings.main(["--data", str(data), "domintan"])
            self.assertEqual(out.getvalue().count("domintan/53.json 11*sqrt(2)"), lines)


if __name__ == "__main__":
    unittest.main()
