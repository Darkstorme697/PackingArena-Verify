"""The Lean statements we write, and how the report of the judge is read. Lean itself
is not needed: tests/lean/ and tools/check_lean_statements.py ask it."""

import json
import random
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import judge_lean  # noqa: E402
from packing_verify import lean  # noqa: E402
from packing_verify.numbers import parse  # noqa: E402

FAMILIES = lean.families()


def claim(family, n, kind, value):
    """The statement on one line, without its name and without `:= by sorry`."""
    text = " ".join(lean.statement(FAMILIES[family], n, kind, value).split())
    start, end = "theorem %s_%d_%s : " % (family, n, kind), " := by sorry"
    assert text.startswith(start) and text.endswith(end), text
    return text[len(start):-len(end)]


def read_back(text):
    """A number as Lean reads it: `√` binds more tightly than `*`, which goes before `+`."""
    return parse(re.sub(r"√(\d[\d.]*)", r"sqrt(\1)", text).replace("√(", "sqrt("))


class Statements(unittest.TestCase):
    def test_the_three_kinds(self):
        self.assertEqual(claim("squinsqu", 5, "arrangement", "2+sqrt(2)/2"), "Nonempty (Packing 5 (Square 1) (Square (2 + √2 / 2)))")
        self.assertEqual(claim("squinsqu", 5, "optimal", "2+sqrt(2)/2"), "IsLeast {s : ℝ | Nonempty (Packing 5 (Square 1) (Square s))} (2 + √2 / 2)")
        self.assertEqual(claim("squinsqu", 11, "lower_bound", "3.8"), "3.8 ∈ lowerBounds {s : ℝ | Nonempty (Packing 11 (Square 1) (Square s))}")

    def test_the_shapes(self):
        for family, words in (("cirincir", "(Circle 1) (Circle (Real.toNNReal 2))"), ("triinpen", "(RegularPolygon 3 1) (RegularPolygon 5 2)"),
                              ("hexinoct", "(RegularPolygon 6 1) (RegularPolygon 8 2)"), ("taninl", "(Tan 1) (LTromino 2)"),
                              ("lindom", "(LTromino 1) (Domino 2)"), ("domintan", "(Domino 1) (Tan 2)"),
                              ("semcirinquacir", "(Semicircle 1) (QuarterCircle (Real.toNNReal 2))"), ("quacirincir", "(QuarterCircle 1) (Circle (Real.toNNReal 2))")):
            self.assertEqual(claim(family, 3, "arrangement", "2"), "Nonempty (Packing 3 %s)" % words)
        self.assertEqual({f[key] for f in FAMILIES.values() for key in ("piece", "container")}, {*lean.SHAPES, *lean.FREE})

    def test_the_free_containers(self):
        holds = "Nonempty (Packing 2 (Circle 1) (Ellipse a b))"
        self.assertEqual(claim("cirinaell", 2, "arrangement", "3*sqrt(3)/2"), "∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = 3 * √3 / 2 ∧ " + holds)
        self.assertEqual(claim("cirinaell", 2, "optimal", "3*sqrt(3)/2"), "IsLeast {s : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = s ∧ %s} (3 * √3 / 2)" % holds)
        self.assertEqual(claim("squinatri", 3, "lower_bound", "3.5"), "3.5 ∈ lowerBounds {s : ℝ | ∃ base foot height : ℝ, 0 < base ∧ 0 < height ∧ "
                         "base * height / 2 = s ∧ Nonempty (Packing 3 (Square 1) (Triangle base foot height))}")

    def test_published_digits_are_rounded_up(self):
        for value, size in (("5.301+", "5.302"), ("3+", "4"), ("2.99+", "3"), ("0.82842+", "0.82843")):
            self.assertEqual(claim("squinsqu", 9, "arrangement", value), "Nonempty (Packing 9 (Square 1) (Square %s))" % size)
            for kind in ("optimal", "lower_bound"):
                with self.assertRaises(ValueError):
                    claim("squinsqu", 9, kind, value)

    def test_numbers_keep_their_structure(self):
        rng = random.Random(5)

        def random_number(depth):
            if depth == 0:
                return rng.choice(("1", "2", "3", "0.5", "12.25"))
            a, b = random_number(depth - 1), random_number(rng.randrange(depth))
            return rng.choice(("(%s)+(%s)", "(%s)-(%s)", "(%s)*(%s)", "(%s)/(%s)")) % (a, b) if rng.random() < 0.8 else "sqrt(%s)" % a
        for value in ["3-(2-1)", "8/(4/2)", "2*(3+4)", "-(2)+5", "-(1+2)*3+20", "2*sqrt(2+sqrt(2))/3", "(1+2)*3-4*(5-6)"] + [random_number(3) for _ in range(300)]:
            tree = parse(value)
            self.assertEqual(read_back(lean.write(tree)[0]), tree, value)

    def test_what_has_no_meaning_is_refused(self):
        for n, kind, value in ((0, "optimal", "2"), (True, "optimal", "2"), (5, "best", "2"), (5, "optimal", "0"), (5, "optimal", "1-2"),
                               (5, "optimal", "1/0"), (5, "optimal", "sqrt(1-2)"), (5, "optimal", "2 := by simp"), (5, "arrangement", "x")):
            with self.assertRaises((ValueError, ArithmeticError), msg=(n, kind, value)):
                lean.statement(FAMILIES["squinsqu"], n, kind, value)

    def test_a_statement_for_every_record(self):
        for family in FAMILIES.values():
            n = family["logo_n"]
            text = lean.challenge(family, n, "arrangement", lean.record_value(family["id"], n))
            self.assertEqual((text.count("sorry"), text.count("theorem ")), (1, 1))


class Definitions(unittest.TestCase):
    """A statement has the definitions that it needs, and no other."""

    ALL = lean.DEFINITIONS.read_text(encoding="utf-8")
    NEW = "\n/-- A shape for other cases. -/\ndef Rhombus (side : ℝ) : Set ℝ² :=\n  {p : ℝ² | |p 0| + |p 1| < side}\n"

    def names(self, theorem, text=None):
        return re.findall(r"^(?:def|structure) (\w+)", lean.definitions(theorem, text), re.M)

    def test_only_those_of_the_case(self):
        needs = {"circle": ["Circle"], "semicircle": ["Circle", "Semicircle"], "quarter-circle": ["Circle", "QuarterCircle"], "tan": ["Tan"], "domino": ["Domino"], "l-tromino": ["LTromino"], "square": ["Square"],
                 "x-pentomino": ["XPentomino"], "t-tetromino": ["XPentomino", "TTetromino"], "any-ellipse": ["Ellipse"], "any-triangle": ["Triangle"]}
        order = self.names(" ".join(re.findall(r"\w+", self.ALL)))
        for family in FAMILIES.values():
            expected = {name for key in ("piece", "container") for name in needs.get(family[key], ["RegularPolygon"])} | {"Packing"}
            names = self.names(lean.statement(family, 3, "optimal", "2"))
            self.assertEqual(names, [name for name in order if name in expected], family["id"])

    def test_they_are_copied_word_for_word(self):
        self.assertEqual(lean.definitions(self.ALL), self.ALL)
        head = self.ALL[:self.ALL.index("/--")]
        for family in FAMILIES.values():
            text = lean.definitions(lean.statement(family, 3, "optimal", "2"))
            self.assertTrue(text.startswith(head) and text.endswith("⊆ S\n"))
            self.assertTrue(all(block in self.ALL for block in text[len(head):].split("\n\n")))

    def test_what_changes_a_statement(self):
        def changed(text):
            theorems = {f["id"]: lean.statement(f, 3, "optimal", "2") for f in FAMILIES.values()}
            return {name for name, theorem in theorems.items() if lean.definitions(theorem, text) != lean.definitions(theorem)}

        def about(*shapes):
            return {f["id"] for f in FAMILIES.values() if {f["piece"], f["container"]} & set(shapes)}

        self.assertEqual(changed(self.ALL + self.NEW), set())
        self.assertEqual(changed(self.ALL.replace("\n/-- A tan,", self.NEW + "\n/-- A tan,")), set())
        self.assertEqual(changed(self.ALL.replace("p 0 + p 1 < leg", "p 0 + p 1 ≤ leg")), about("tan"))
        self.assertEqual(changed(self.ALL.replace("|p 0| < side / 2", "|p 0| < side / 3")), about("x-pentomino", "t-tetromino"))
        self.assertEqual(changed(self.ALL.replace("Pairwise fun", "Pairwise  fun")), set(FAMILIES))
        # What Lean reads before the definitions may change them all, and so may a new one that takes a name they use.
        self.assertEqual(changed(self.ALL.replace("open scoped NNReal", "open scoped NNReal Real")), set(FAMILIES))
        self.assertEqual(changed(self.ALL.replace("\n/--\nA square", self.NEW.replace("Rhombus", "Set") + "\n/--\nA square")), set(FAMILIES))

    def test_nothing_else_among_them(self):
        for other in ('\nlocal notation "x" => 1\n', "\ninstance : Inhabited ℝ := ⟨0⟩\n", "\ndef Bare : ℕ := 1\n", "\n/-- Two. -/\ndef A : ℕ := 1\ndef B : ℕ := 2\n",
                      "\n/-- Cut. -/\ndef A : ℕ :=\n\n  1\n", "\n/-- Simp. -/\n@[simp] def A : ℕ := 1\n"):
            with self.assertRaisesRegex(ValueError, "not a definition", msg=other):
                lean.definitions("theorem", self.ALL + other)


def report(judgement, **steps):
    names = ["resolve_dependencies", "build_challenge", "export_challenge", "build_solution", "export_solution", "compare_statements", "check_axioms"]
    all_steps = {name: {"judgement": "success"} for name in names} | {"kernel_reports": {"lean": {"judgement": "success"}}}
    return {"judgement": judgement, "sandboxed": True, "report": all_steps | steps}


FAILED = {"judgement": "failure", "output": {"proc": {"stdout": "line 3", "stderr": "error"}}}
SAID = {"judgement": "failure", "output": {"str": {"string": "line 3\nerror"}}}
SKIPPED = {"judgement": "skipped"}


class Judge(unittest.TestCase):
    def test_accepted_only_when_everything_was_done(self):
        self.assertEqual(judge_lean.verdict(report("accepted"))[:2], (True, "checked by lean"))
        for steps in ({"check_axioms": SKIPPED}, {"compare_statements": SKIPPED}, {"kernel_reports": {}}, {"kernel_reports": {"lean": SKIPPED}}):
            with self.assertRaises(judge_lean.CannotJudge):
                judge_lean.verdict(report("accepted", **steps))

    def test_refused_with_the_reason(self):
        for steps, words in (({"build_solution": FAILED}, "does not compile"), ({"export_solution": FAILED}, "missing"),
                             ({"compare_statements": SAID, "check_axioms": SKIPPED}, "this statement"), ({"check_axioms": SAID}, "axiom"),
                             ({"kernel_reports": {"lean": {"judgement": "success"}, "nanoda": FAILED}}, "refused by nanoda")):
            accepted, reason, details = judge_lean.verdict(report("failure", **steps))
            self.assertIs(accepted, False)
            self.assertIn(words, reason)
            self.assertEqual(details, "line 3\nerror")
        # What Lake says when the proof imports the whole of Mathlib.
        whole = {"judgement": "failure", "output": {"proc": {"stderr": "error: read-only file system (error code: 30)\nerror: build failed"}}}
        self.assertIn("Import only the modules", judge_lean.verdict(report("failure", build_solution=whole))[1])

    def test_our_faults_say_nothing_about_the_proof(self):
        for name in ("resolve_dependencies", "build_challenge", "export_challenge"):
            with self.assertRaises(judge_lean.CannotJudge):
                judge_lean.verdict(report("failure", **{name: FAILED}))

    def test_the_project_that_is_judged(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            judge_lean.prepare(folder, FAMILIES["squinsqu"], 5, "optimal", "2+sqrt(2)/2", b"the proof")
            config = json.loads((folder / "comparator.json").read_text(encoding="utf-8"))
            self.assertEqual((config["theorem_names"], sorted(config["permitted_axioms"])),
                             (["SquarePacking.squinsqu_5_optimal"], ["Classical.choice", "Quot.sound", "propext"]))
            self.assertEqual((folder / "Solution.lean").read_bytes(), b"the proof")
            self.assertEqual((folder / "Challenge.lean").read_text(encoding="utf-8"), lean.challenge(FAMILIES["squinsqu"], 5, "optimal", "2+sqrt(2)/2"))

    def test_a_proof_is_judged_without_its_comments(self):
        for text, bare in (
            ("a -- b\nc", "a     \nc"), ("/-- d -/ theorem", "         theorem"), ("/- a /- b -/ c -/ d", " " * 18 + "d"), ("a /- b\n é -/ c", "a     \n      c"),
            ("/-/ a -/ b", " " * 9 + "b"), ("a /- never closed", "a" + " " * 16),
            ('"-- a" -- b', '"-- a"     '), ('"\\"-- a"', '"\\"-- a"'), ("'\"' -- \"", "'\"'     "), ("'\\'' -- a", "'\\''     "), ("h' '\\x41' -- '", "h' '\\x41'     "),
            ('r"\\" -- "', 'r"\\"     '), ('r#"a"--"# -- b', 'r#"a"--"#     '), ("«a--b» -- c", "«a--b»     "), ("let x <--1", "let x <--1"), ("a-1 / -b - /b", "a-1 / -b - /b"),
        ):
            self.assertEqual(lean.without_comments(text), bare, text)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "Solution.lean")
            path.write_bytes("exact h -- é\n".encode())
            self.assertEqual(judge_lean.read_proof(path), (b"exact h     \n", None))

    def test_the_size_of_a_proof(self):
        bare = "theorem a : b := by\n  simp\n"
        self.assertEqual(lean.size(bare), len(bare) - 1)
        for text in ("-- c\n" + bare, "/-- c -/\n" + bare, bare.replace("\n", "\r\n"), bare + "\n\n   \n", bare.replace("simp", "simp   -- c")):
            self.assertEqual(lean.size(text), lean.size(bare), text)
        self.assertEqual(lean.size("é"), 2)
        self.assertEqual(lean.size("-- nothing"), 0)

    def test_files_that_are_not_read(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "Solution.lean")
            for data in (b"\xff\xfe", b" " * (judge_lean.MAX_BYTES + 1)):
                path.write_bytes(data)
                self.assertIs(judge_lean.judge(FAMILIES["squinsqu"], 5, "optimal", "2", path)[0], False)

    def test_no_proof_is_run_by_a_user_of_docker(self):
        with tempfile.TemporaryDirectory() as folder:
            proof, socket = Path(folder, "Solution.lean"), Path(folder, "docker.sock")
            proof.write_bytes(b"x")
            socket.touch()
            with mock.patch.object(judge_lean, "SOCKETS", (str(socket),)), mock.patch.object(judge_lean, "run") as run:
                with self.assertRaisesRegex(judge_lean.CannotJudge, "use another user"):
                    judge_lean.judge(FAMILIES["squinsqu"], 5, "optimal", "2", proof)
            run.assert_not_called()

    def test_mathlib_must_be_where_the_sandbox_sees_it(self):
        with self.assertRaisesRegex(judge_lean.CannotJudge, "hides the home folder"):
            judge_lean.packages_of(Path.home() / "lean", sandbox=True)
        with self.assertRaisesRegex(judge_lean.CannotJudge, "not a built project"):
            judge_lean.packages_of(Path.home() / "no such project")


if __name__ == "__main__":
    unittest.main()
