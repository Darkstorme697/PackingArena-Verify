"""Judge a Lean proof.

The verdict is not ours: it is given by `lake comparator`, the tool that comes with
Lean for this very use. We write the statement (packing_verify/lean.py), it is
given the proof, and it accepts only if

* the proof proves our statement, with our definitions, not look-alikes;
* it uses no axiom but the three of ordinary mathematics (so no `sorry`, no
  `native_decide`, no axiom of its own);
* the kernel of Lean and the five other checkers that come with it accept it.

The proof is someone else's program: it is compiled in a sandbox (bubblewrap),
without network, and this script never runs or imports anything it produced.
On a machine that matters, run it as a user without any right (setup_judge.sh).

    python tools/judge_lean.py squinsqu 5 optimal Solution.lean
    python tools/judge_lean.py squinsqu 11 lower_bound --value 3.8 Solution.lean

Prints one line of JSON. Exit code: 0 accepted, 1 refused, 2 could not judge.
"""

import argparse
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from packing_verify import lean  # noqa: E402

AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
MAX_BYTES = 2_000_000
PROJECT = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")

# The steps of comparator, in order, and what it means to fail there.
STEPS = (
    ("resolve_dependencies", None),
    ("build_challenge", None),
    ("export_challenge", None),
    ("build_solution", "the proof does not compile"),
    ("export_solution", "the theorem is missing from the proof"),
    ("compare_statements", "the proof is not a proof of this statement"),
    ("check_axioms", "the proof relies on an axiom that is not allowed"),
)

# Mathlib is built before the proof comes, and the sandbox keeps it as it is.
UNBUILT = ": it needs a part of Mathlib that is not built here. Import only the modules that the proof uses, not the whole of Mathlib"

# The sandbox does not hide these. Whoever may write to one is root on this machine.
SOCKETS = ("/run/docker.sock", "/run/podman/podman.sock", "/run/containerd/containerd.sock")


class CannotJudge(Exception):
    """The fault is on our side, or the machine's: nothing is said about the proof."""


def read_proof(path):
    data = Path(path).read_bytes()
    if len(data) > MAX_BYTES:
        return None, "the file is larger than %d bytes" % MAX_BYTES
    try:
        return lean.without_comments(data.decode("utf-8")).encode("utf-8"), None
    except UnicodeDecodeError:
        return None, "the file is not UTF-8 text"


def prepare(folder, family, n, kind, value, proof):
    """A new project: our settings, our statement, the proof."""
    for name in PROJECT:
        shutil.copyfile(ROOT / "lean" / name, folder / name)
    (folder / "Challenge.lean").write_text(lean.challenge(family, n, kind, value), encoding="utf-8", newline="\n")
    (folder / "Solution.lean").write_bytes(proof)
    config = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [lean.theorem_name(family, n, kind)],
        "permitted_axioms": AXIOMS,
    }
    (folder / "comparator.json").write_text(json.dumps(config, indent=1), encoding="utf-8")


def packages_of(project, sandbox=False):
    """For Lake: take Mathlib and the rest from a project where they are already built,
    in the versions of our manifest, instead of downloading them for every proof."""
    manifest = json.loads((ROOT / "lean" / "lake-manifest.json").read_text(encoding="utf-8"))
    folder = Path(project).resolve() / ".lake" / "packages"
    if sandbox and folder.is_relative_to(Path.home().resolve()):
        raise CannotJudge("the sandbox hides the home folder: put %s elsewhere" % project)
    packages = [{"type": "path", "dir": str(folder / p["name"]), **{k: p[k] for k in ("name", "scope", "inherited", "configFile")}}
                for p in manifest["packages"]]
    missing = [p["dir"] for p in packages if not os.path.isdir(p["dir"])]
    if missing:
        raise CannotJudge("not a built project, no %s" % missing[0])
    return {"version": manifest["version"], "packages": packages}


def text_of(step):
    output = step.get("output") or {}
    if "str" in output:
        return output["str"]["string"]
    process = output.get("proc") or {}
    return "\n".join(filter(None, (process.get("stdout"), process.get("stderr"))))


def verdict(report):
    """(accepted, reason, details) from the report of comparator."""
    steps = report["report"]
    if report["judgement"] == "accepted":
        # Read again what the verdict rests on, rather than one word.
        done = [steps[name]["judgement"] for name in ("compare_statements", "check_axioms")]
        kernels = steps["kernel_reports"]
        if done != ["success"] * 2 or not kernels or any(k["judgement"] != "success" for k in kernels.values()):
            raise CannotJudge("accepted, but a step was not done: %s" % json.dumps(steps)[:2000])
        return True, "checked by " + ", ".join(sorted(kernels)), ""
    for name, meaning in STEPS:
        step = steps[name]
        if step["judgement"] == "success":
            continue
        if meaning is None:
            raise CannotJudge("%s: %s" % (name, text_of(step)[-2000:]))
        text = text_of(step)
        if name == "build_solution" and "read-only file system" in text.lower():
            meaning += UNBUILT
        return False, meaning, text[-4000:]
    refusing = {name: k for name, k in steps["kernel_reports"].items() if k["judgement"] != "success"}
    return False, "refused by " + ", ".join(sorted(refusing)), "\n".join(text_of(k) for k in refusing.values())[-4000:]


def run(folder, seconds, sandbox):
    command = ["lake", "comparator", "--json", "--paranoid"]
    if not sandbox:
        command.append("--inadvisably-no-sandbox")
    process = subprocess.Popen(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = process.communicate(timeout=seconds)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.communicate()
        return None
    if process.returncode not in (0, 1):
        raise CannotJudge(err.decode("utf-8", "replace")[-2000:])
    report = json.loads(out)
    if (process.returncode == 0) != (report["judgement"] == "accepted"):
        raise CannotJudge("exit code %d, but the report says %s" % (process.returncode, report["judgement"]))
    if sandbox and report["sandboxed"] is not True:
        raise CannotJudge("the proof was not compiled in a sandbox")
    return report


def judge(family, n, kind, value, path, seconds=3600, sandbox=True, project=None):
    proof, refusal = read_proof(path)
    if refusal:
        return False, refusal, ""
    for way_out in SOCKETS if sandbox else ():
        if os.access(way_out, os.W_OK):
            raise CannotJudge("the proof could leave the sandbox by %s: use another user (tools/setup_judge.sh)" % way_out)
    with tempfile.TemporaryDirectory(prefix="judge-") as folder:
        folder = Path(folder)
        prepare(folder, family, n, kind, value, proof)
        if project:
            (folder / ".lake").mkdir()
            (folder / ".lake" / "package-overrides.json").write_text(json.dumps(packages_of(project, sandbox)), encoding="utf-8")
        report = run(folder, seconds, sandbox)
    if report is None:
        return False, "the check took more than %d minutes" % (seconds // 60), ""
    return verdict(report)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Judge a Lean proof of the statement of a case.")
    parser.add_argument("family")
    parser.add_argument("n", type=int)
    parser.add_argument("kind", choices=lean.KINDS)
    parser.add_argument("proof")
    parser.add_argument("--value", help="by default, the value of the record")
    parser.add_argument("--seconds", type=int, default=3600)
    parser.add_argument("--mathlib", metavar="PROJECT", help="a built copy of lean/, outside your home folder, whose Mathlib is used instead of a new download")
    parser.add_argument("--no-sandbox", action="store_true", help="only for a proof you wrote yourself")
    args = parser.parse_args(argv)
    known = lean.families()
    if args.family not in known:
        parser.error("unknown family %s" % args.family)
    value = args.value or lean.record_value(args.family, args.n)
    if value is None:
        parser.error("no record for this case: give --value")
    try:
        accepted, reason, details = judge(
            known[args.family], args.n, args.kind, value, args.proof, args.seconds, not args.no_sandbox, args.mathlib)
    except (CannotJudge, ValueError, ArithmeticError, OSError) as error:
        print(json.dumps({"accepted": None, "reason": "could not judge: %s" % error}, ensure_ascii=False))
        return 2
    print(json.dumps({"accepted": accepted, "reason": reason, "details": details}, ensure_ascii=False))
    return 0 if accepted else 1


if __name__ == "__main__":
    sys.exit(main())
