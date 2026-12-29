"""The integers of packing_verify/sieve.py only save time: with them or without them, the same answers. Packings of the
records, as they are, then spoiled by a lot, by very little, and around the thirty digits that the sieve keeps."""

import random
import re
import unittest
from fractions import Fraction
from pathlib import Path
from unittest import mock

from packing_verify import rows, store, verify
from packing_verify.shapes import DIMENSIONS, FREE, SHAPES
from packing_verify.sieve import Sieve

DATA = Path(__file__).resolve().parents[1] / "data"
DIGITS = (1, 2, 6, 9, 12, 14, 15, 16, 25, 29, 30, 31, 32, 45)


class Nothing(Sieve):
    """It proves nothing: everything goes to the exact numbers."""

    def add(self, *piece):
        super().add(*piece)
        return False

    def unsettled(self):
        return ((i, j) for i in range(len(self.near)) for j in range(i + 1, len(self.near)))


def nudged(text, some, digit):
    """The number, a little larger or smaller."""
    step = "0." + "0" * (digit - 1) + str(some.randint(1, 9))
    sign = some.choice("+-")
    if some.random() < 0.5 or not re.fullmatch(r"-?[0-9]+([.][0-9]+)?", text):
        return "%s%s%s" % (text, sign, step)
    value = Fraction(text) + (Fraction(step) if sign == "+" else -Fraction(step))
    tens = max(digit, len(text.partition(".")[2]))
    whole = str(abs(value.numerator) * 10 ** tens // value.denominator).rjust(tens + 1, "0")
    return "-" * (value < 0) + whole[:-tens] + "." + whole[-tens:]


def spoiled(certificate, some):
    cert = dict(certificate, placements=[dict(p) for p in certificate["placements"]])
    pieces, digit = cert["placements"], some.choice(DIGITS)
    piece, kind = some.choice(pieces), some.choice(("move", "move", "turn", "side", "all", "same", "swap", "unit", "quarter", "far"))
    lengths = [key for keys in DIMENSIONS.values() for key in keys if key in cert]
    if kind == "move":
        axis = some.choice("xy")
        piece[axis] = nudged(piece[axis], some, digit)
    elif kind == "turn":
        piece["turn"] = nudged(piece.get("turn", "0"), some, digit)
    elif kind == "side":
        cert["side"] = nudged(cert["side"], some, digit)
    elif kind == "all":
        for p in pieces:
            p["x"] = nudged(p["x"], some, digit)
    elif kind == "same":
        piece.update(some.choice(pieces))
    elif kind == "swap":
        piece["x"], piece["y"] = piece["y"], piece["x"]
    elif kind == "unit":
        key = some.choice(lengths or ["unit"])
        cert[key] = nudged(cert.get(key, "1"), some, digit)
    elif kind == "far":
        piece["x"] = some.choice("+-").strip("+") + "1" + "0" * some.choice((3, 19, 60))
    else:
        piece["quarter"] = some.randint(0, 3)
    return cert


class SameAnswers(unittest.TestCase):
    def answers(self, case, cert):
        def answer():
            r = verify.check_certificate(case, cert)
            return r.valid, r.errors, r.side

        fast = answer()
        with mock.patch.object(verify, "Sieve", Nothing):
            self.assertEqual(fast, answer(), (case, cert))
        return fast[0]

    def test_with_and_without(self):
        some, valid = random.Random(1), []
        folders = sorted((DATA / "records").iterdir())
        for folder in folders:
            small = sorted((p for p in folder.glob("*.json") if 1 < int(p.stem) < 26), key=lambda p: int(p.stem))
            records = [r for r in map(store.read, some.sample(small, min(4, len(small)))) if "certificate" in r.get("best", {})]
            for record in records[:2]:
                cert = {k: v for k, v in record["best"]["certificate"].items() if k != "credit"}
                self.assertTrue(self.answers(record["case"], cert), record["case"])
                valid += [self.answers(record["case"], spoiled(cert, some)) for _ in range(3)]
        # Both answers come often, or this test says nothing.
        self.assertGreater(min(valid.count(True), valid.count(False)), len(valid) // 10)
        self.assertGreater(len(valid), 3 * len(folders))

    def test_free_containers_with_and_without(self):
        some, valid = random.Random(2), []
        for container in FREE:
            for piece in SHAPES:
                for n in (2, some.randint(3, 25)):
                    case = {"piece": piece, "container": container, "n": n}
                    cert = {k: v for k, v in rows.on_file(DATA, case)["best"]["certificate"].items() if k != "credit"}
                    self.assertTrue(self.answers(case, cert), case)
                    valid += [self.answers(case, spoiled(cert, some)) for _ in range(3)]
        self.assertGreater(min(valid.count(True), valid.count(False)), len(valid) // 10)

    def test_a_contact_by_less_than_the_digits_of_the_sieve(self):
        case, tiny = {"piece": "square", "container": "square", "n": 2}, "0." + "0" * 40 + "1"
        for x, side, expected in (("3/2", "2", True), ("3/2-" + tiny, "2", False), ("3/2+" + tiny, "2", False), ("3/2+" + tiny, "2+" + tiny, True)):
            cert = {"side": side, "placements": [{"x": "1/2", "y": "1/2"}, {"x": x, "y": "1/2"}]}
            self.assertEqual(self.answers(case, cert), expected, x)


if __name__ == "__main__":
    unittest.main()
