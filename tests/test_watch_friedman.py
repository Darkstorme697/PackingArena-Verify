"""tools/watch_friedman.py, on small pages written here: nothing is downloaded."""

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import watch_friedman as watch  # noqa: E402

LINK = "https://erich-friedman.github.io/packing/hexinsqu/"


def page(*cells):
    return "<table><tr>%s</tr></table>" % "".join("<td>%d.<br>%s</td>" % cell for cell in cells)


def record(value, found="Ada Low", **best):
    best = {"value": value, "sources": [{"name": "Erich's Packing Center", "url": LINK}], **best}
    if found:
        best["found"] = {"name": found, "date": "2026-05"}
    return {"best": best}


def lines(cell, rec, n=5, family="hexinsqu"):
    return watch.differences(family, LINK, page((n, cell)), {n: rec} if rec else {})


class Compare(unittest.TestCase):
    def test_nothing_to_say(self):
        found = "s = 3.76776+<br>Found by Ada Low in May 2026."
        for rec in (record("3.76776+"), record("3.767766952967"), record("2+5*sqrt(2)/4"),
                    record("3.7", "Bob"),                       # ours is better
                    record("3.76777+"), record("3.767779"),     # one unit, the same person
                    record("3.9", note="Published as 3.76776+; no packing checked here has these digits."),
                    record("3.76776+", "Ada")):                 # part of the name
            self.assertEqual(lines(found, rec), [], rec)
        self.assertEqual(lines("s = 3<br>Trivial.", record("3", None, trivial=True)), [])
        self.assertEqual(lines("s = 3<br>Trivial.", record("3")), [])
        self.assertEqual(lines("s = 3<br>Proved by Eve in 2026.", record("3", None, fills=True)), [])
        self.assertEqual(lines("s = 3<br>Proved by Eve in 2026.", record("3", None, proved={"name": "Max"})), [])

    def test_accents_do_not_change_a_person(self):
        self.assertEqual(lines("s = 3.5+<br>Found by Frits Gobel in 1979.", record("3.5+", "Frits Göbel")), [])

    def test_better_value(self):
        cell = "s = 3.76776+<br>Found by Eve Hill in December 2026."
        for ours in ("3.76777+", "3.767779", "3.9", "4"):
            self.assertEqual(lines(cell, record(ours)), [
                "hexinsqu 5: better value 3.76776+, found by Eve Hill (2026-12); ours is %s, found by Ada Low (2026-05)" % ours])
        self.assertEqual(len(lines("s = 3.76776+<br>Found by Ada Low in May 2026.", record("3.7678"))), 1)
        self.assertEqual(len(lines("s = 2 + √2 = 3.41421+<br>Found by Ada Low in May 2026.", record("3.41422"))), 1)

    def test_an_exact_value_and_a_rounded_side(self):
        cell = "s = 2 + √2 = 3.41421+<br>Found by Ada Low in May 2026."
        self.assertEqual(lines(cell, record("3.414213563")), [])

    def test_same_value_of_somebody_else(self):
        cell = "s = 3.76776+<br>Found by Eve Hill in December 2026."
        self.assertEqual(lines(cell, record("3.767766952967")), [
            "hexinsqu 5: same value 3.76776+, found by Eve Hill (2026-12) there and by Ada Low (2026-05) here"])
        self.assertEqual(len(lines(cell, record("3.76776+", None, trivial=True))), 1)

    def test_no_record_and_proof(self):
        self.assertEqual(lines("s = 3.5+<br>Found by Eve in 2026.", None), [
            "hexinsqu 5: no record; the page has 3.5+, found by Eve (2026)"])
        cell = "s = 3.5+<br>Found by Ada Low in May 2026.<br>Proved by Max in 2026."
        self.assertEqual(lines(cell, record("3.5+")), ["hexinsqu 5: proof by Max (2026) for 3.5+"])
        self.assertEqual(lines(cell, record("3.2")), ["hexinsqu 5: proved optimal at 3.5+ by Max (2026), but ours is 3.2"])

    def test_settled(self):
        cell = "s = %s<br>Found by %s in December 2026."
        rec = record("5.95174+", "Eckard Specht")
        self.assertEqual(lines(cell % ("5.95174+", "Beppe Björkland"), rec, 22, "cirinhex"), [])
        self.assertEqual(len(lines(cell % ("5.95173+", "Beppe Björkland"), rec, 22, "cirinhex")), 1)
        self.assertEqual(len(lines(cell % ("5.95174+", "Eve Hill"), rec, 22, "cirinhex")), 1)
        self.assertEqual(len(lines(cell % ("5.95174+", "Beppe Björkland"), rec, 23, "cirinhex")), 1)

    def test_a_finder_with_a_link_to_their_own_work(self):
        rec = record("3.767766952967")
        rec["best"]["found"]["sources"] = [{"name": "GitHub", "url": "https://github.com/ada/packings"}]
        cell = "s = %s<br>Found by Eve Hill in December 2026."
        self.assertEqual(lines(cell % "3.76776+", rec), [])
        self.assertEqual(len(lines(cell % "3.76775+", rec)), 1)

    def test_what_cannot_be_read(self):
        good = "s = 3.5+<br>Found by Ada Low in May 2026."
        recs = {n: record("3.5+") for n in range(1, 6)}
        self.assertEqual(watch.differences("hexinsqu", LINK, page(*((n, good) for n in range(1, 5))), recs), [
            "hexinsqu 5: the case on the page could not be read"])
        self.assertEqual(lines("s = 3.5+<br>Fond by Ada.", record("3.5+")), ["hexinsqu 5: the credit on the page could not be read"])
        for text in ("", "<html>Moved</html>", page((1, good), (2, good))):
            with self.assertRaises(watch.Unreadable):
                watch.differences("hexinsqu", LINK, text, recs)


class Texts(unittest.TestCase):
    def test_plain(self):
        self.assertEqual(watch.plain("a\n::set-output name=x::@eve ```\u202e\x1b[0m##[error]"), "a : :set-output name=x: :(at)eve '''[0m# [error]")
        for text in (":::::", "\u200b::", ":\u200b:", "`\u200b``"):
            self.assertNotIn("::", watch.plain(text))
            self.assertNotIn("`", watch.plain(text))
        self.assertEqual(len(watch.plain("x" * 999)), watch.MAX_LINE)

    def test_hostile_name(self):
        cell = "s = 3.5+<br>Found by ```&#10;@eve &#58;:warning::$(id) in May 2026."
        for line in map(watch.plain, lines(cell, record("3.5+"))):
            for bad in ("`", "@", "::", "\n"):
                self.assertNotIn(bad, line)

    def test_only_new_lines_make_a_comment(self):
        body, comment = watch.issue_texts(["a", "b"])
        self.assertEqual(watch.listed(body), ["a", "b"])
        self.assertEqual(watch.listed(comment), ["a", "b"])
        self.assertIsNone(watch.issue_texts(["b", "a"], body)[1])
        self.assertIsNone(watch.issue_texts(["b"], body.replace("\n", "\r\n") + "\n")[1])
        self.assertEqual(watch.listed(watch.issue_texts(["b", "c"], body)[1]), ["c"])
        empty, comment = watch.issue_texts([], body)
        self.assertIsNone(comment)
        self.assertEqual(watch.listed(empty), [])
        self.assertEqual(watch.listed(watch.issue_texts(["a"], empty)[1]), ["a"])

    def test_a_long_list_fits_in_an_issue(self):
        many = [watch.plain("%d %s" % (i, "x" * 500)) for i in range(1000)]
        body, comment = watch.issue_texts(many)
        self.assertLess(max(len(body), len(comment)), 65536)
        self.assertIn("700 more lines", body)


class Run(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = pathlib.Path(folder.name)
        (self.dir / "data/records/hexinsqu").mkdir(parents=True)
        (self.dir / "pages").mkdir()
        families = [{"id": "hexinsqu", "links": {"friedman": LINK}}, {"id": "tint", "links": {}}]
        (self.dir / "data/families.json").write_text(json.dumps({"families": families}), encoding="utf-8")
        (self.dir / "data/records/hexinsqu/5.json").write_text(json.dumps(record("3.6")), encoding="utf-8")

    def run_on(self, text):
        (self.dir / "pages/hexinsqu.html").write_text(text, encoding="utf-8")
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = watch.main(["--data", str(self.dir / "data"), "--pages", str(self.dir / "pages"), "--issue", str(self.dir / "new")])
        return code, out.getvalue(), err.getvalue()

    def test_a_difference(self):
        code, out, _ = self.run_on(page((5, "s = 3.5+<br>Found by Eve in 2026.")))
        self.assertEqual((code, out), (0, "hexinsqu 5: better value 3.5+, found by Eve (2026); ours is 3.6, found by Ada Low (2026-05)\n"))
        self.assertEqual((self.dir / "new/lines.txt").read_text(encoding="utf-8"), out)
        self.assertTrue((self.dir / "new/comment.md").is_file())

    def test_no_difference(self):
        self.assertEqual(self.run_on(page((5, "s = 3.6+<br>Found by Ada Low in 2026.")))[:2], (0, ""))
        self.assertEqual((self.dir / "new/lines.txt").read_text(encoding="utf-8"), "")
        self.assertFalse((self.dir / "new/comment.md").exists())

    def test_a_lost_page_fails_and_writes_nothing(self):
        code, _, err = self.run_on("<p>::error::moved</p>")
        self.assertEqual(code, 1)
        self.assertIn("not read: hexinsqu", err)
        self.assertNotIn("moved", err)
        self.assertFalse((self.dir / "new").exists())


if __name__ == "__main__":
    unittest.main()
