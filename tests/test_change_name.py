import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools"), str(ROOT / "tests")]

import change_name  # noqa: E402
from packing_verify.records import check_record, dumps, record_path  # noqa: E402

SQUARE = {"x": "1/2", "y": "1/2"}


def record(n, found, source=None, credit=None, credit_source=None, value=None):
    """n unit squares in a row, in a square: the names on it, and the deposits that these come from."""
    def sources(number):
        return [{"name": "Packing Arena", "license": "CC BY 4.0", **({"id": "deposit-%d" % number} if number else {})}]
    certificate = {"side": str(n), "placements": [{"x": "%d/2" % (2 * i + 1), "y": "1/2"} for i in range(n)]}
    if credit:
        certificate["credit"] = {"name": credit, "sources": sources(credit_source)}
    return {"format": "packing-arena-record-1", "case": {"piece": "square", "container": "square", "n": n},
            "best": {"value": value or str(n), "found": {"name": found, "date": "2026-12-22"}, "sources": sources(source), "certificate": certificate},
            "credits": {"first_lean_proof": None, "best_proof": None, "lower_bound": None}}


class ChangeName(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = Path(tmp.name)
        (self.data / "families.json").write_text((ROOT / "data/families.json").read_text(encoding="utf-8"), encoding="utf-8")
        for r in (record(2, "Ada", 5), record(3, "Bob", None, "Ada", 6), record(5, "Bob", 7), record(6, "Ada")):
            self.assertTrue(check_record(r).ok, check_record(r).errors)
            self.path(r["case"]["n"]).parent.mkdir(parents=True, exist_ok=True)
            self.path(r["case"]["n"]).write_text(dumps(r), encoding="utf-8", newline="\n")

    def path(self, n):
        return record_path(self.data, {"piece": "square", "container": "square", "n": n})

    def names(self):
        found = []
        for n in (2, 3, 5, 6):
            best = json.loads(self.path(n).read_text(encoding="utf-8"))["best"]
            found.append((best["found"]["name"], best["certificate"].get("credit", {}).get("name")))
        return found

    def change(self, name, *confirmed, deposits=((5, 2), (6, 3), (9, 5), (10, 8))):
        """9 was replaced by a packing of Bob, and there is no record for 10."""
        file = self.data / "change.json"
        file.write_text(json.dumps({"name": name, "confirmed_names": confirmed, "deposits": [
            {"id": i, "case": {"piece": "square", "container": "square", "n": n}, **({"ai": ai[0]} if ai else {})} for i, n, *ai in deposits]}), encoding="utf-8")
        said = io.StringIO()
        with redirect_stdout(said):
            status = change_name.main([str(file), "--data", str(self.data)])
        return status, said.getvalue()

    def test_what_a_user_has_published(self):
        kept = [self.path(n).read_bytes() for n in (5, 6)]
        self.assertEqual(self.change(" Ada Lovelace "), (0, "2 record(s) changed\n"))
        # Not the same name on a record that came from elsewhere.
        self.assertEqual(self.names(), [("Ada Lovelace", None), ("Bob", "Ada Lovelace"), ("Bob", None), ("Ada", None)])
        self.assertEqual([self.path(n).read_bytes() for n in (5, 6)], kept)
        for n in (2, 3):
            text = self.path(n).read_text(encoding="utf-8")
            self.assertTrue(check_record(json.loads(text)).ok)
            self.assertEqual(text, dumps(json.loads(text)))
        # Again, as after a run that stopped halfway.
        self.assertEqual(self.change("Ada Lovelace"), (0, "0 record(s) changed\n"))

    def test_a_packing_that_serves_for_fewer_pieces(self):
        """The record of 4 pieces has the packing that Ada deposited for 5, as packing_verify/obvious.py writes it."""
        fewer = record(4, "Ada")
        fewer["best"]["found"]["sources"] = record(5, "Ada", 5)["best"]["sources"]
        self.path(4).write_text(dumps(fewer), encoding="utf-8", newline="\n")
        self.assertEqual(self.change("Ada L.", "Ada L.", deposits=((5, 2, True),)), (0, "2 record(s) changed\n"))
        new = json.loads(self.path(4).read_text(encoding="utf-8"))
        self.assertTrue(check_record(new).ok, check_record(new).errors)
        self.assertEqual(new["best"]["found"], {**fewer["best"]["found"], "name": "Ada L.", "ai": True})

    def test_what_they_say_of_ai(self):
        def said():
            two, three, five = (json.loads(self.path(n).read_text(encoding="utf-8"))["best"] for n in (2, 3, 5))
            return [p.get("ai") for p in (two["found"], three["found"], three["certificate"]["credit"], five["found"])]

        for ais, expected, changed in (((True, False), [True, None, None, None], 1), ((True, True), [True, None, True, None], 1),
                                       ((True, True), [True, None, True, None], 0), ((False, False), [None] * 4, 2)):
            self.assertEqual(self.change("Ada", "Ada", deposits=((5, 2, ais[0]), (6, 3, ais[1]), (9, 5, True))), (0, "%d record(s) changed\n" % changed))
            self.assertEqual((said(), self.names_of_two()), (expected, ["Ada", "Ada"]))
            for n in (2, 3):
                self.assertTrue(check_record(json.loads(self.path(n).read_text(encoding="utf-8"))).ok)

    def test_the_name_of_somebody_else(self):
        before = self.names()
        for name in ("Bob", "B\u00f6b", "Packing Arena"):
            status, said = self.change(name)
            self.assertEqual(status, 3, name)
            self.assertTrue(said.startswith("nothing changed: name already credited: %s. If it is yours, " % name), said)
            self.assertLess(len(said), 400)
        # Not either when all that the user published was replaced since.
        self.assertEqual(self.change("Bob", deposits=((9, 5),))[0], 3)
        self.assertEqual(self.names(), before)
        self.assertEqual(self.change("Bob", "Bob")[0], 0)
        self.assertEqual(self.names(), [("Bob", None), ("Bob", "Bob"), ("Bob", None), ("Ada", None)])

    def test_the_same_name_written_better(self):
        self.path(6).unlink()  # the only other Ada
        self.assertEqual(self.change("ADA")[0], 0)
        self.assertEqual(self.change("Ada L.")[0], 0)
        self.assertEqual(self.names_of_two(), ["Ada L.", "Ada L."])

    def names_of_two(self):
        two, three = (json.loads(self.path(n).read_text(encoding="utf-8"))["best"] for n in (2, 3))
        return [two["found"]["name"], three["certificate"]["credit"]["name"]]

    def test_a_name_that_cannot_be_published(self):
        before = self.names()
        for name in ("", "\u202eadA", "a\nb"):
            self.assertEqual(self.change(name)[0], 1, name)
        self.assertEqual(self.names(), before)


if __name__ == "__main__":
    unittest.main()
