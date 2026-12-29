"""The record files: coordinates written once, and what is checked again."""

import copy
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify import files, store  # noqa: E402
from packing_verify.carry import load  # noqa: E402
from packing_verify.records import CREDIT_SLOTS, RECORD_FORMAT, dumps  # noqa: E402

GIT = ["git", "-c", "user.name=Ada", "-c", "user.email=ada@example.org", "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false"]


def record(n, side=4, name="Ada", pieces=None, **more):
    """n squares, the first ones of a grid of side 4, or these pieces."""
    pieces = pieces or [(x, y) for y in range(4) for x in range(4)]
    placements = [{"x": "%d.5" % x, "y": "%d.5" % y} for x, y in pieces[:n]]
    return {"format": RECORD_FORMAT, "case": {"piece": "square", "container": "square", "n": n},
            "best": {"value": str(side), "found": {"name": name}, "sources": [{"name": "Here"}], "certificate": {"side": str(side), "placements": placements, **more}},
            "credits": dict.fromkeys(CREDIT_SLOTS)}


class Store(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.data = self.root / "data"
        self.folder = self.data / "records" / "squinsqu"

    def path(self, n):
        return self.folder / ("%d.json" % n)

    def write(self, *records, gone=()):
        store.write({**{self.path(r["case"]["n"]): r for r in records}, **{self.path(n): None for n in gone}})

    def bases(self):
        """{n: the n that has its coordinates, or None}"""
        return {int(p.stem): store.certificate_of(json.loads(p.read_text(encoding="utf-8"))).get("first_of") for p in self.folder.glob("*.json")}

    def test_coordinates_are_written_once(self):
        other = [(x, y) for x in range(4) for y in range(4)]
        records = [record(15), record(14, name="Eve"), record(13, note="as it is", credit={"name": "Eve"}), record(12, side=5), record(11, pieces=other), record(10, field="Q"), record(9, unit="1")]
        self.write(*records)
        self.assertEqual(self.bases(), {15: None, 14: 15, 13: 15, 12: None, 11: None, 10: None, 9: None})
        for r in records:  # the same, in the same order
            self.assertEqual(dumps(store.read(self.path(r["case"]["n"]))), dumps(r))
        self.assertEqual({n: dumps(r) for n, r in store.read_folder(self.folder).items()}, {r["case"]["n"]: dumps(r) for r in records})
        self.assertEqual(len(load(self.data)), 7)
        for n, outline in store.outlines(self.folder).items():
            path = self.folder / ("%d.json" % n)
            self.assertNotIn("placements", store.certificate_of(outline))
            self.assertEqual(dumps(store.filled_in(path, outline)), dumps(store.read(path)))
        self.assertNotIn("placements", self.path(14).read_text(encoding="utf-8"))

    def test_they_move_when_their_file_changes(self):
        self.write(record(15), record(14), record(13))
        self.write(record(15, side=3.9))  # not checked here
        self.assertEqual(self.bases(), {15: None, 14: None, 13: 14})
        self.write(record(16))
        self.assertEqual(self.bases(), {16: None, 15: None, 14: 16, 13: 16})
        self.write(gone=[16])
        self.assertEqual(self.bases(), {15: None, 14: None, 13: 14})
        for n in (14, 13):
            self.assertEqual(dumps(store.read(self.path(n))), dumps(record(n)))
        self.write(dict(record(14), best=dict(record(14)["best"], certificate=None)))
        self.assertEqual((self.bases()[13], dumps(store.read(self.path(13)))), (None, dumps(record(13))))

    def test_only_what_changes_is_written(self):
        self.write(record(15), record(14), record(9, side=5))
        texts = {n: self.path(n).read_text(encoding="utf-8").replace("\n", "\n ") for n in (15, 14, 9)}
        for n, text in texts.items():
            self.path(n).write_text(text, encoding="utf-8")
        self.write(record(3, side=7))
        self.assertEqual({n: self.path(n).read_text(encoding="utf-8") for n in texts}, texts)

    def test_a_file_that_names_the_wrong_one(self):
        self.write(record(15), record(14), record(13))
        good = json.loads(self.path(13).read_text(encoding="utf-8"))
        self.assertTrue(files.check_file(str(self.path(13))).ok)

        def said(change):
            bad = copy.deepcopy(good)
            change(bad)
            self.path(13).write_text(json.dumps(bad), encoding="utf-8")
            some = [files.check_file(str(self.path(13)), among).errors for among in ((), {str(self.path(n)) for n in range(1, 20)})]
            self.assertEqual(some[0], some[1])
            return " ".join(some[0])

        def certificate(**more):
            return lambda r: r["best"]["certificate"].update(more)

        self.assertEqual(said(lambda r: None), "")
        for many in (14, 13, 12, 0, -15, True, "15", 15.0, None, [15], {"n": 15}, 10 ** 300):
            self.assertIn("first_of", said(certificate(first_of=many)), many)
        self.assertIn("another container", said(certificate(side="5")))
        self.assertIn("another container", said(certificate(unit="2")))
        self.assertIn("another container", said(certificate(field="Q(sqrt2)")))
        self.assertIn("first_of", said(certificate(placements=[])))
        self.assertIn("another container", said(lambda r: r["case"].update(container="circle")))
        self.assertIn("beats the value", said(lambda r: r["best"].update(value="5")))
        self.assertIn("first_of", said(lambda r: r.update(case=13)))
        self.assertIn("unknown certificate keys", said(certificate(more=1)))

    def test_the_same_pieces_are_checked_once(self):
        """And with the file that has them, they are refused."""
        bad = [(0, 0)] * 2 + [(x, y) for y in range(1, 4) for x in range(4)]
        self.write(record(14, pieces=bad), record(13, pieces=bad), record(12, side=5))
        paths = [str(self.path(n)) for n in (12, 13, 14)]
        self.assertEqual([r.ok for r in files.check_files(paths)], [True, True, False])
        self.assertEqual([r.ok for r in files.check_files(paths[:2])], [True, False])

    def git(self, *words):
        return subprocess.run([*GIT, "-C", str(self.root), *words], check=True, capture_output=True, text=True).stdout.strip()

    def test_only_what_has_changed_is_checked(self):
        self.write(record(15), record(14), record(9, side=5))
        shutil.copytree(self.folder, self.data / "records" / "taninsqu")
        for name in ("data/families.json", "packing_verify/verify.py", "README.md", "data/certificates/squinsqu-9-optimal-a.json"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text("{}", encoding="utf-8")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "one")
        good, all_of_them = self.git("rev-parse", "HEAD"), list(files.files_under([str(self.data)]))

        def checked(since=good):
            with mock.patch.multiple(files, ROOT=self.root, DATA=self.data):
                return {Path(p).relative_to(self.data).as_posix() for p in files.changed_since(since, all_of_them)}

        everything = {Path(p).relative_to(self.data).as_posix() for p in all_of_them}
        self.assertEqual(checked(), set())
        (self.root / "README.md").write_text("more", encoding="utf-8")
        self.path(9).write_text("{}", encoding="utf-8")
        self.assertEqual(checked(), {"records/squinsqu/9.json"})
        self.path(15).write_text("{}", encoding="utf-8")
        self.assertEqual(checked(), {"records/squinsqu/%d.json" % n for n in (9, 14, 15)})
        self.git("checkout", "-q", ".")
        (self.data / "certificates/squinsqu-9-optimal-a.json").unlink()
        self.assertIn("records/squinsqu/9.json", checked())
        self.git("checkout", "-q", ".")
        self.assertEqual(checked("0" * 40), everything)
        self.assertEqual(checked("--stat"), everything)
        for name in ("data/families.json", "packing_verify/verify.py"):
            (self.root / name).write_text("more", encoding="utf-8")
            self.assertEqual(checked(), everything)
            self.git("checkout", "-q", ".")

    def test_the_data_are_written_so(self):
        """Each packing of the records is on file once."""
        for folder in sorted((ROOT / "data" / "records").iterdir())[::12]:
            records = store.read_folder(folder)
            on_file = {int(p.stem): store.certificate_of(json.loads(p.read_text(encoding="utf-8"))).get("first_of") for p in folder.glob("*.json")}
            self.assertEqual({n: many for n, many in on_file.items() if many}, store.shared(records), folder.name)


if __name__ == "__main__":
    unittest.main()
