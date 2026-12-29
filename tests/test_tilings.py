"""The obvious packings: pieces of a regular tiling and layers along the sides, as tight as they can be from the start."""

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
from packing_verify import layers, obvious, rows, store  # noqa: E402
from packing_verify.records import RECORD_FORMAT, check_record  # noqa: E402
from packing_verify.rows import certificate  # noqa: E402
from packing_verify.tilings import CONTAINERS, layouts, tilings, written  # noqa: E402
from packing_verify.verify import check_certificate  # noqa: E402

PIECES = ("square", "domino", "l-tromino", "t-tetromino", "x-pentomino")
BOUND = {"name": "A", "sources": [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}], "value": "15"}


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
                    case = {"piece": piece, "container": container, "n": n}
                    result = check_certificate(case, certificate(written(piece, container, n, found[n])))
                    self.assertTrue(result.valid, (case, result.errors))
                    self.assertAlmostEqual(result.side, found[n][0], 9)

    def test_the_size_is_exact_and_needs_no_tightening(self):
        for piece, container, n, side in (("x-pentomino", "square", 9, "17*sqrt(5)/5"), ("x-pentomino", "square", 36, "32*sqrt(5)/5"), ("x-pentomino", "square", 40, "5*sqrt(10)"),
                                          ("domino", "tan", 55, "11*sqrt(2)"), ("t-tetromino", "tan", 36, "25*sqrt(2)/2"), ("square", "tan", 121, "23*sqrt(2)/2"),
                                          ("domino", "square", 225, "31*sqrt(2)/2"), ("square", "square", 100, "10"), ("square", "t-tetromino", 21, "8/3")):
            self.assertEqual(written(piece, container, n, layouts(piece, container, n)[n])["side"], side)

    def test_the_tilings_cover_the_plane_once(self):
        for piece, area in zip(PIECES, (1, 2, 3, 4, 5)):
            self.assertTrue(tilings(piece))
            for w, _shift, h, pieces in tilings(piece):
                self.assertEqual(w * h, area * len(pieces))


class Layers(unittest.TestCase):
    CASES = [(piece, "tan") for piece in ("square", "domino", "l-tromino", "t-tetromino", "triangle")] + [("triangle", container) for container in layers.IN_RECTANGLES]

    def test_all_of_them_are_packings_and_grow_with_n(self):
        for piece, container in self.CASES:
            self.assertTrue(layers.knows(piece, container))
            found = layers.search(piece, container, 40)
            sizes = [size for size, *_how in found[1:]]
            self.assertEqual(sizes, sorted(sizes))
            for n in (1, 2, 3, 7, 24, 40):
                result = check_certificate({"piece": piece, "container": container, "n": n}, certificate(layers.written(piece, container, n, found[n])))
                self.assertTrue(result.valid, (piece, container, n, result.errors))
                self.assertAlmostEqual(result.side, found[n][0], 9)

    def test_the_size_is_exact(self):
        # 45 squares in stairs and 14 along the long side; 120 and 22; stairs alone; a full triangle.
        for piece, container, n, side in (("square", "tan", 59, "10+sqrt(2)"), ("square", "tan", 142, "16+sqrt(2)"), ("square", "tan", 528, "33"), ("triangle", "square", 1, "1"),
                                          ("triangle", "tan", 1, "sqrt(6)/2"), ("triangle", "domino", 7, "sqrt(3)"), ("l-tromino", "tan", 1, "3")):
            self.assertEqual(layers.written(piece, container, n, layers.search(piece, container, n)[n])["side"], side)

    def test_they_are_as_good_as_tilings_in_a_tan(self):
        for piece in ("square", "domino", "l-tromino", "t-tetromino"):
            for (mine, *_how), (other, _where) in zip(layers.search(piece, "tan", 60)[1:], layouts(piece, "tan", 60)[1:]):
                self.assertLess(mine, other + 1e-9)


class Records(unittest.TestCase):
    def folder(self, *records):
        data = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (data / "records" / "domintan").mkdir(parents=True)
        (data / "families.json").write_text(json.dumps({"n_max": 60, "families": [{"id": "domintan", "piece": "domino", "container": "tan"}]}), encoding="utf-8")
        for r in records:
            store.write({data / "records" / "domintan" / ("%d.json" % r["case"]["n"]): r})
        return data

    def test_a_record_with_no_packing_or_a_larger_one_gets_it(self):
        found = {"name": "B"}
        data = self.folder(record("domino", "tan", 53), record("domino", "tan", 54, value="15.5+", found=found, sources=[{"name": "B"}]),
                           record("domino", "tan", 55, value="16", found=found, sources=[{"name": "B"}]),
                           record("domino", "tan", 52, value="16", proved=found, sources=[{"name": "B"}]))
        new = {path.stem: r for path, r in obvious.better(data / "records" / "domintan", obvious.packings("domino", "tan", 60))}
        self.assertEqual({n: r["best"]["value"] for n, r in new.items()}, {"53": "14+sqrt(2)", "55": "11*sqrt(2)"})
        for r in new.values():
            self.assertTrue(check_record(r).ok, check_record(r).errors)
            self.assertNotIn("found", r["best"])
        self.assertEqual(new["53"]["credits"]["lower_bound"], BOUND)

    def test_a_family_without_an_obvious_packing_is_left_alone(self):
        data = self.folder(record("domino", "tan", 53))
        self.assertEqual(list(obvious.better(data / "records" / "domintan", None)), [])

    def test_a_value_that_is_cut_is_not_larger(self):
        """11*sqrt(2) = 15.556349...: the record is as good, whatever its last digits are. It only gets coordinates."""
        old = {"value": "15.55634+", "found": {"name": "B"}, "sources": [{"name": "B"}]}
        ((path, new),) = obvious.better(self.folder(record("domino", "tan", 55, **old)) / "records" / "domintan", obvious.packings("domino", "tan", 60))
        self.assertEqual(new["best"], {**old, "value": "11*sqrt(2)", "published": "15.55634+", "certificate": new["best"]["certificate"]})
        self.assertTrue(check_record(new).ok)
        store.write({path: new})
        self.assertEqual(list(obvious.better(path.parent, obvious.packings("domino", "tan", 60))), [])

    def test_a_packing_of_more_pieces_is_one_of_fewer(self):
        found, where = {"name": "B", "date": "2020", "ai": True}, [{"name": "C"}]
        packing = certificate(written("domino", "tan", 55, layouts("domino", "tan", 55)[55]))
        data = self.folder(record("domino", "tan", 40), record("domino", "tan", 50, value="20", trivial=True, sources=where), record("domino", "tan", 55, value="11*sqrt(2)", found=found, sources=where, certificate=packing))
        new = {path.stem: r["best"] for path, r in obvious.better(data / "records" / "domintan", None)}
        self.assertEqual({(n, b["value"], b["found"]["date"], b["found"]["ai"], b["found"]["sources"][0]["name"], len(b["certificate"]["placements"])) for n, b in new.items()},
                         {("50", "11*sqrt(2)", "2020", True, "C", 50)})  # 40 has none: this one would be too loose

    def test_the_tool_writes_them_once(self):
        data = self.folder(record("domino", "tan", 53))
        for lines in (1, 0):
            with redirect_stdout(io.StringIO()) as out:
                obvious_packings.main(["--data", str(data), "domintan"])
            self.assertEqual(out.getvalue().count("domintan/53.json 14+sqrt(2)"), lines)
        # Every case that has no record has its packing in rows.
        known = {int(path.stem) for path in data.glob("records/domintan/*.json")}
        self.assertEqual([p["n"] for p in json.loads((data / "rows/domintan.json").read_text(encoding="utf-8"))["packings"]], [n for n in range(1, 61) if n not in known])
        self.assertEqual(rows.problems(data), [])


if __name__ == "__main__":
    unittest.main()
