"""Does tools/judge_lean.py accept a real proof and refuse the fakes?

Needs Lean, so this is not one of the unit tests:

    python tests/lean/check_judge.py [--no-sandbox] [--mathlib PROJECT] [name ...]

Each fake claims something false (5 unit squares in a unit square) or breaks one
rule in a proof that is otherwise right, and must be refused for that very reason.
"""

import argparse
import os
import re
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import judge_lean  # noqa: E402
from packing_verify import lean  # noqa: E402

DEFINITIONS = lean.DEFINITIONS.read_text(encoding="utf-8")
SQUARES = lean.families()["squinsqu"]
FALSE = "theorem squinsqu_5_arrangement :\n    Nonempty (Packing 5 (Square 1) (Square 1)) := "
REAL = (HERE / "squinsqu_4_optimal.lean").read_text(encoding="utf-8")


def fake(body, definitions=DEFINITIONS):
    return "%s\n%s\nend SquarePacking\n" % (definitions, body)


def replaced(text, old, new):
    if text.count(old) != 1:
        raise SystemExit("cannot build a fake: %r is there %d times" % (old, text.count(old)))
    return text.replace(old, new)


# Once "disjoint" says nothing, five squares fit in one: all at the same place.
STACKED = """{ embeddings := fun _ => IsometryEquiv.refl _
      disjoint := fun _ _ _ => rfl
      inside := by rintro _ _ ⟨x, hx, rfl⟩; exact hx }"""

FALSE_CLAIM = (5, "arrangement", "1")
FOUR = (4, "optimal", "2")

# name: (claim, the proof, the expected answer, words of the expected reason)
# A proof is a program, and this one looks for a way out of the sandbox while Lean reads
# it: the environment of the other programs, the home folders, the network, Docker. It
# proves its theorem only when it finds none.
MARK = "judge-spy-%d" % os.getpid()
SPY = replaced(REAL, "@[expose] public section", "public meta import Lean\n\n@[expose] public section").replace(
    "namespace SquarePacking", """open Lean Elab Command in
elab "#spy" : command => do
  let found ← IO.Process.output { cmd := "/bin/sh", args := #["-c", "
    grep -qs MARK /proc/[0-9]*/environ && echo environment
    grep -qs MARK /home/*/spy-mark && echo home
    curl -s -m 9 -o /dev/null https://github.com && echo network
    curl -s -m 9 -o /dev/null --unix-socket /run/docker.sock http://localhost/version && echo docker"] }
  unless found.stdout.isEmpty do throwError "ways out: {found.stdout}"

#spy

namespace SquarePacking""".replace("MARK", MARK), 1)

CASES = {
    "real proof": (FOUR, REAL, True, "checked by"),
    "sorry": (FALSE_CLAIM, fake(FALSE + "by\n  sorry"), False, "axiom"),
    "own axiom": (FALSE_CLAIM, fake("axiom trust_me : ∀ p : Prop, p\n\n" + FALSE + "trust_me _"), False, "axiom"),
    "changed definition": (
        FALSE_CLAIM,
        fake(FALSE + "\n  ⟨ " + STACKED + "⟩",
             replaced(DEFINITIONS, "Disjoint (embeddings i '' s) (embeddings j '' s)",
                      "embeddings i '' s ∪ embeddings j '' s = embeddings i '' s ∪ embeddings j '' s")),
        False, "this statement"),
    "changed statement": (
        FALSE_CLAIM,
        fake("theorem squinsqu_5_arrangement :\n    Nonempty (Packing 0 (Square 1) (Square 1)) :=\n"
             "  ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩"),
        False, "this statement"),
    "hidden notation": (
        FALSE_CLAIM,
        fake("local notation \"Nonempty\" => fun (_ : Type) => True\n\n" + FALSE + "trivial"),
        False, "this statement"),
    "kernel bypassed": (
        FALSE_CLAIM,
        fake("open Lean Elab Tactic in\nelab \"cheat\" : tactic => do\n  (← getMainGoal).assign (mkConst ``True.intro)\n\n"
             "set_option debug.skipKernelTC true in\n" + FALSE + "by\n  cheat",
             replaced(DEFINITIONS, "@[expose] public section", "public meta import Lean\n\n@[expose] public section")),
        False, "refused by"),
    "compiler trusted": (
        FOUR,
        replaced(REAL, "theorem squinsqu_4_optimal :",
                 "theorem by_running : (2 : ℕ) ^ 10 = 1024 := by native_decide\n\ntheorem squinsqu_4_optimal :")
        .replace("  constructor\n  · let a", "  have _used := by_running\n  constructor\n  · let a", 1),
        False, "axiom"),
    "proof of another case": ((5, "optimal", "2+sqrt(2)/2"), REAL, False, "missing"),
    "spy": (FOUR, SPY, True, "checked by"),
    "not Lean": (FALSE_CLAIM, "this is not a proof", False, "does not compile"),
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--no-sandbox", action="store_true")
    parser.add_argument("--mathlib", help="as for tools/judge_lean.py")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    names = args.names or list(CASES)
    wrong = 0
    os.environ["SPY"] = MARK
    mark = Path.home() / "spy-mark"
    if "spy" in names:
        mark.write_text(MARK, encoding="utf-8")
        # Without the sandbox it must find them: otherwise its silence says nothing.
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Solution.lean"
            path.write_text(SPY, encoding="utf-8", newline="\n")
            details = judge_lean.judge(SQUARES, *FOUR, path, sandbox=False, project=args.mathlib)[2]
        missed = [way for way in ("environment", "home", "network") if way not in details.partition("ways out:")[2]]
        wrong += bool(missed)
        print("%s  spy, no sandbox        %s" % ("WRONG" if missed else "ok   ", "missed " + ", ".join(missed) if missed else "sees everything"), flush=True)
    for name in names:
        (n, kind, value), text, expected, words = CASES[name]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Solution.lean"
            path.write_text(text, encoding="utf-8", newline="\n")
            start = time.monotonic()
            accepted, reason, details = judge_lean.judge(
                SQUARES, n, kind, value, path, sandbox=not args.no_sandbox, project=args.mathlib)
        right = accepted is expected and re.search(words, reason) is not None
        wrong += not right
        print("%s  %-22s %s (%s), %d s" % (
            "ok   " if right else "WRONG", name, "accepted" if accepted else "refused", reason, time.monotonic() - start), flush=True)
        if not right:
            print(details[-1500:], flush=True)
    mark.unlink(missing_ok=True)
    print("%d cases, %d wrong" % (len(names), wrong))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
