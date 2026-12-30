"""The free containers: what comes to them from the circle, the triangle and the tan, and what a deposit leaves there."""

import io
import json
import random
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import add_deposit  # noqa: E402
import limits  # noqa: E402
from packing_verify import free, rows, store  # noqa: E402
from packing_verify.carry import carry, key_of  # noqa: E402
from packing_verify.files import check_file  # noqa: E402
from packing_verify.records import CREDIT_SLOTS, RECORD_FORMAT, SUBMISSION_FORMAT, check_record, compare_values  # noqa: E402
from packing_verify.shapes import FREE, SHAPES  # noqa: E402

DATA = ROOT / "data"
SOURCES = [{"name": "arXiv", "url": "https://arxiv.org/abs/2601.00001"}]


def case(piece, container, n):
    return {"piece": piece, "container": container, "n": n}


class Inherited(unittest.TestCase):
    def test_every_case_has_a_packing(self):
        some = random.Random(1)
        for piece in SHAPES:
            for container in FREE:
                for n in (1, 2, some.randint(3, 40), some.randint(41, 200)):
                    record = rows.on_file(DATA, case(piece, container, n))
                    self.assertEqual(check_record(record).errors, [], record["case"])
                    # No smaller one is known in the containers that are one of these.
                    for held in free.HOLDS[container]:
                        there = rows.on_file(DATA, case(piece, held, n))["best"]
                        self.assertIn(compare_values(record["best"]["value"], free.entry(there, case(piece, held, n))["value"]), (-1, 0, None))

    def test_values(self):
        for container, size, unit, value in (
                ("circle", "1+sqrt(2)", "1", "(1+sqrt(2))*(1+sqrt(2))"), ("circle", "2", "1", "2*2"), ("tan", "2.5", "1", "2.5*2.5/2"),
                ("triangle", "2+2*sqrt(3)", "1", "(2+2*sqrt(3))*(2+2*sqrt(3))*sqrt(3)/4"), ("circle", "1", "0.25", "(1/0.25)*(1/0.25)")):
            placed = {"unit": unit, "side": size, "placements": [{"x": "1", "y": "1/2", "quarter": 1}]}
            new = free.entry({"value": "1", "found": {"name": "Bob"}, "sources": SOURCES, "certificate": placed}, case("square", container, 1))
            self.assertEqual((new["value"], new["certificate"]["side"]), (value, value))
            self.assertNotIn("unit", new["certificate"])
            self.assertEqual(new["certificate"]["placements"], [{"x": "(1)/(0.25)", "y": "(1/2)/(0.25)", "quarter": 1}] if unit != "1" else placed["placements"])

    def test_published_digits(self):
        for container, digits, value in (("circle", "2.1547+", "4.64+"), ("tan", "3.4142+", "5.828+"), ("triangle", "10.0000+", "43.30+")):
            new = free.entry({"value": digits, "found": {"name": "Bob"}, "sources": SOURCES}, case("circle", container, 3))
            self.assertEqual((new["value"], "certificate" in new), (value, False))


class Deposits(unittest.TestCase):
    TWO = case("circle", "any-ellipse", 2)
    BETTER = {"field": "Q(sqrt3)", "side": "3*sqrt(3)/2", "axis": "3/sqrt(2)", "placements": [{"x": "-1", "y": "0"}, {"x": "1", "y": "0"}]}

    def setUp(self):
        self.data = Path(self.enterContext(tempfile.TemporaryDirectory()))
        shutil.copy(DATA / "families.json", self.data)
        store.write({self.data / ("records/cirincir/%d.json" % n): store.read(DATA / ("records/cirincir/%d.json" % n)) for n in (1, 2, 3)})

    def deposit(self, shapes, certificate):
        path = self.data / "deposit.json"
        payload = {"format": SUBMISSION_FORMAT, "case": shapes, "certificate": certificate}
        path.write_text(json.dumps({"id": 1, "created_at": "2026-12-29T00:00:00Z", "display_name": "Ada", "confirmed_names": [], "payload": payload}), encoding="utf-8")
        with redirect_stdout(io.StringIO()) as out:
            status = add_deposit.main([str(path), "--data", str(self.data)])
        return status, out.getvalue()

    def test_only_a_smaller_one_is_kept(self):
        file = self.data / "records/cirinaell/2.json"
        circle = rows.on_file(self.data, self.TWO)["best"]
        self.assertEqual((circle["value"], circle["certificate"]["axis"]), ("2*2", "2"))
        self.assertEqual(self.deposit(self.TWO, circle["certificate"])[0], 1)
        self.assertFalse(file.exists())
        self.assertEqual(self.deposit(self.TWO, self.BETTER)[0], 0)
        self.assertEqual(check_file(str(file)).errors, [])
        found = rows.on_file(self.data, self.TWO)
        self.assertEqual((found["best"]["value"], found["best"]["found"]["name"]), ("3*sqrt(3)/2", "Ada"))
        # The database refuses at once what is not smaller.
        cases = {(piece, container): known for piece, container, known in limits.limits(self.data)["limits"]}
        self.assertEqual({n: value for n, (_limit, value, _full) in cases["circle", "any-ellipse"].items()}, {1: "1*1", 2: "3*sqrt(3)/2", 3: "(1+2*sqrt(3)/3)*(1+2*sqrt(3)/3)"})
        # When the circle gets smaller than the ellipse on file, it takes its place.
        record = store.read(file)
        record["best"].update(value="5", certificate={**record["best"]["certificate"], "side": "5"})
        store.write({file: record})
        self.assertEqual(rows.on_file(self.data, self.TWO)["best"]["value"], "2*2")

    def test_one_piece_less(self):
        """A packing also gives one of fewer pieces, unless a circle has a smaller one."""
        two = self.data / "records/cirincir/2.json"
        circle = store.read(two)
        store.write({two: {**circle, "best": {"value": "2.12", "certificate": {**circle["best"]["certificate"], "side": "2.12"}, "found": {"name": "Bob"}, "sources": SOURCES}}})
        three = {"side": "4.45", "axis": "3.3", "placements": [{"x": "%d" % x, "y": "0"} for x in (-2, 0, 2)]}
        status, said = self.deposit(case("circle", "any-ellipse", 3), three)
        self.assertEqual(status, 0, said)
        self.assertEqual(rows.on_file(self.data, self.TWO)["best"]["value"], "4.45")
        self.assertEqual(rows.on_file(self.data, case("circle", "any-ellipse", 1))["best"]["value"], "1*1")


class Proofs(unittest.TestCase):
    def record(self, shapes, value, proved=None):
        best = {"value": value, "found": {"name": "Bob"}, "sources": SOURCES, "certificate": {"side": value}}
        if proved:
            best["proved"] = {"name": proved, "date": "2026-06", "sources": SOURCES}
        return {"format": RECORD_FORMAT, "case": shapes, "best": best, "credits": dict.fromkeys(CREDIT_SLOTS)}

    def carried(self, *records):
        return carry({key_of(r["case"]): r for r in records})

    def test_from_the_best_triangle_to_the_tan(self):
        proof = self.record(case("circle", "any-triangle", 2), "6+4*sqrt(2)", "Tej Stead")
        tan = self.carried(proof, self.record(case("circle", "tan", 2), "2+2*sqrt(2)"))[key_of(case("circle", "tan", 2))]
        self.assertEqual((tan["best"]["proved"]["name"], tan["best"]["proved"]["from"]), ("Tej Stead", proof["case"]))
        # In an equilateral one, it is a bound alone: sqrt((6+4*sqrt(2)) / (sqrt(3)/4)).
        triangle = self.carried(proof, self.record(case("circle", "triangle", 2), "2+2*sqrt(3)"))[key_of(case("circle", "triangle", 2))]
        self.assertEqual((triangle["credits"]["lower_bound"]["value"], "proved" in triangle["best"]), ("5.188482606253", False))

    def test_between_two_pieces_of_a_free_container(self):
        # Two halves make a circle: 2 circles need what 4 halves have, at least.
        proof = self.record(case("circle", "any-ellipse", 2), "3*sqrt(3)/2", "Tej Stead")
        four = self.carried(proof, self.record(case("circle", "semicircle", 1), "2"), self.record(case("semicircle", "any-ellipse", 2), "2"))
        self.assertNotIn(key_of(case("semicircle", "any-ellipse", 2)), four)  # 3*sqrt(3)/2 / 2²: less than the areas
        proof = self.record(case("semicircle", "any-ellipse", 4), "5/2", "Ada")
        two = self.carried(proof, self.record(case("circle", "any-ellipse", 2), "3*sqrt(3)/2"))[key_of(case("circle", "any-ellipse", 2))]
        self.assertEqual(two["credits"]["lower_bound"]["value"], "5/2")


if __name__ == "__main__":
    unittest.main()
