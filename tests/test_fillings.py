"""The cases whose pieces fill the container: found from the shapes, and closed to proofs."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "tests")]

import certify  # noqa: E402
import fill_containers  # noqa: E402
from certified import claim_of, contribution  # noqa: E402
from packing_verify import lean  # noqa: E402
from packing_verify.fillings import complete, coordinates, filled, problems  # noqa: E402
from packing_verify.files import check_file  # noqa: E402
from packing_verify.records import check_record, dumps, fills  # noqa: E402
from packing_verify.shapes import SHAPES  # noqa: E402
from packing_verify.verify import check_certificate  # noqa: E402

N = 60


class Fillings(unittest.TestCase):
    def test_all_of_them_are_packings_that_leave_no_room(self):
        count = 0
        for piece in SHAPES:
            for container in SHAPES:
                for n in filled(piece, container, N):
                    case = {"piece": piece, "container": container, "n": n}
                    certificate = coordinates(piece, container, n, N)
                    result = check_certificate(case, certificate)
                    self.assertTrue(result.valid and fills(case, certificate["side"]), (case, result.errors))
                    count += 1
        self.assertGreater(count, 100)

    def test_which_ones(self):
        for shape in SHAPES:
            self.assertEqual(filled(shape, shape, N)[0], 1)
        for piece, container, numbers in (
                ("triangle", "triangle", [k * k for k in range(1, 8)]),
                ("tan", "tan", sorted([k * k for k in range(1, 8)] + [2 * k * k for k in range(1, 6)])),
                ("tan", "domino", [4, 8, 16, 32, 36]), ("triangle", "hexagon", [6, 24, 54]),
                ("l-tromino", "l-tromino", [k * k for k in range(1, 8)]),
                ("l-tromino", "square", [12, 27, 48]),  # and not 3
                ("l-tromino", "cross", [15, 60]), ("square", "cross", [5, 20, 45]), ("t-tetromino", "cross", [20]),
                ("t-tetromino", "square", [4, 16, 36]), ("t-tetromino", "t-tetromino", [1, 16]), ("domino", "t-tetromino", [8, 32]),
                ("cross", "square", []), ("cross", "cross", [1]), ("circle", "square", []), ("circle", "circle", [1]), ("hexagon", "triangle", [])):
            self.assertEqual(filled(piece, container, N), numbers, (piece, container))
        # Sizes that are not made of smaller ones.
        self.assertTrue({31 ** 2, 29 ** 2, 23 ** 2} <= set(filled("l-tromino", "l-tromino", 1000)))
        self.assertIn(3 * 17 ** 2, filled("l-tromino", "square", 1000))


class NewFamily(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.data = Path(folder.name)
        doc = json.loads((ROOT / "data/families.json").read_text(encoding="utf-8"))
        doc.update(n_max=20, families=[f for f in doc["families"] if f["id"] in ("squincross", "linl")])
        (self.data / "families.json").write_text(json.dumps(doc), encoding="utf-8")

    def record(self, name):
        return json.loads((self.data / "records" / name).read_text(encoding="utf-8"))

    def test_its_records_are_written(self):
        self.assertIn("linl, n = 1, linl, n = 4", problems(self.data)[0])
        with redirect_stdout(io.StringIO()) as said:
            fill_containers.main(["--data", str(self.data)])
        self.assertEqual(sorted(said.getvalue().split()), sorted("records/%s.json" % name for name in ("linl/1", "linl/4", "linl/9", "linl/16", "squincross/5", "squincross/20")))
        self.assertEqual((problems(self.data), list(complete(self.data))), ([], []))
        for path in self.data.glob("records/*/*.json"):
            self.assertEqual(check_record(json.loads(path.read_text(encoding="utf-8"))).errors, [])
        five = self.record("squincross/5.json")["best"]
        self.assertEqual((five["value"], five["trivial"], five["fills"], "found" in five), ("1", True, True, False))

    def test_what_a_record_says_stays_when_only_the_drawing_is_missing(self):
        source = [{"name": "Erich's Packing Center"}]
        for name, best in (("linl/4", {"value": "2", "trivial": True, "fills": True, "sources": source}), ("squincross/5", {"value": "1.1+", "found": {"name": "Ada"}, "sources": source})):
            family, n = name.split("/")
            piece, container = (lean.families()[family][k] for k in ("piece", "container"))
            path = self.data / "records" / (name + ".json")
            path.parent.mkdir(parents=True)
            path.write_text(dumps({"format": "packing-arena-record-1", "case": {"piece": piece, "container": container, "n": int(n)}, "best": best,
                                   "credits": {"first_lean_proof": None, "best_proof": None, "lower_bound": None}}), encoding="utf-8")
        with redirect_stdout(io.StringIO()):
            fill_containers.main(["--data", str(self.data)])
        four, five = self.record("linl/4.json")["best"], self.record("squincross/5.json")["best"]
        self.assertEqual((four["sources"], len(four["certificate"]["placements"])), (source, 4))
        self.assertEqual((five["value"], "found" in five), ("1", False))  # a packing that leaves room is no record any more


class NoProof(unittest.TestCase):
    """It is said before anybody writes one, and not once it is certified."""

    SAID = "no proof is needed: the pieces fill the container"

    def test_by_the_verifier(self):
        with tempfile.TemporaryDirectory() as tmp:
            for n, kind, value, errors in ((4, "optimal", None, [self.SAID]), (4, "lower_bound", "2", [self.SAID]), (5, "optimal", None, [])):
                path = Path(tmp, "contribution.json")
                path.write_text(json.dumps(contribution(claim_of(n=n, kind=kind, value=value))), encoding="utf-8")
                self.assertEqual(check_file(str(path)).errors, errors, (n, kind))
            # A value that is not the one of the record is refused too, as on the site.
            path.write_text(json.dumps(dict(contribution(claim_of()), value="3")), encoding="utf-8")
            self.assertIn("the record is now", check_file(str(path)).errors[0])

    def test_when_the_statement_is_written(self):
        for kind in ("optimal", "lower_bound"):
            with redirect_stderr(io.StringIO()) as said, self.assertRaises(SystemExit):
                lean.main(["taninsqu", "8", kind])
            self.assertIn(self.SAID, said.getvalue())

    def test_before_it_is_judged(self):
        env = {"FAMILY": "taninsqu", "N": "8", "KIND": "optimal", "REPOSITORY": "ada/proofs"}
        with self.assertRaisesRegex(certify.Refused, self.SAID):
            certify.the_claim(env)
        self.assertEqual(certify.the_claim(dict(env, REPOSITORY=certify.OWN))[1:], (8, "optimal", "2"))


if __name__ == "__main__":
    unittest.main()
