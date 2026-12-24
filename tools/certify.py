"""Judge a Lean proof, and write what GitHub signs when it is accepted.

Run by .github/workflows/certify.yml. Everything comes from the environment, so that no
input is ever read as an option or as a line of the shell:

  FAMILY, N, KIND, BOUND   the claim; BOUND is for a lower bound only
  REPOSITORY, PROOF        the repository of the proof, and its path there
  SOURCE                   the folder where that repository was checked out
  OUT                      a new folder, for proof.lean and claim.json
  MATHLIB, JUDGE           as tools/setup_judge.sh made them
  GITHUB_OUTPUT            where the next steps read the path, the hash and the name of the certificate

Exit code: 0 accepted, 1 refused, 2 could not judge.
"""

import json
import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import judge_lean  # noqa: E402
from packing_verify import certificates, lean  # noqa: E402

OWN = "Darkstorme697/PackingArena-Verify"


class Refused(Exception):
    pass


def the_claim(env):
    """(family, n, kind, value) of the claim, once it is known to be one of ours."""
    family = lean.families().get(env["FAMILY"])
    if family is None:
        raise Refused("unknown family %r: write a name such as squinsqu" % env["FAMILY"])
    if not (env["N"].isascii() and env["N"].isdigit() and len(env["N"]) <= 6):
        raise Refused("n must be a positive integer, got %r" % env["N"])
    n, kind, bound = int(env["N"]), env["KIND"], env.get("BOUND", "").strip()
    if kind not in certificates.LEAN_KIND.values():
        raise Refused("kind must be optimal or lower_bound, got %r" % kind)
    best = lean.best_on_file(family["id"], n)
    record = best.get("value")
    if record is None:
        raise Refused("the site has no record for %s, n = %d" % (family["id"], n))
    if "fills" in best and env["REPOSITORY"] != OWN:  # lean.yml certifies our example, which is one of these cases
        raise Refused("no proof is needed: the pieces fill the container")
    if kind == "optimal" and bound:
        raise Refused("a proof of optimality is about the record, %s: leave the bound out" % record)
    if kind == "lower_bound" and not bound:
        raise Refused("a lower bound is needed")
    value = bound or record
    try:
        lean.statement(family, n, kind, value)
    except (ValueError, ArithmeticError) as e:
        raise Refused(str(e)) from None
    return family, n, kind, value


def git(folder, *args):
    done = subprocess.run(["git", "-C", str(folder), *args], capture_output=True)
    if done.returncode:
        raise Refused("git %s: %s" % (args[0], done.stderr.decode("utf-8", "replace").strip()[:300]))
    return done.stdout


def the_proof(folder, repository, path):
    """The proof as git has it, and where it is. Not read as a file: a link could lead anywhere on this machine."""
    if not certificates.REPOSITORY.fullmatch(repository):
        raise Refused("the repository must be written owner/name, got %r" % repository)
    if len(path) > certificates.MAX_PATH or not certificates.PATH.fullmatch(path):
        raise Refused("the path of the proof must end with .lean and have only letters, digits, and ._-/ : %r" % path)
    commit = git(folder, "rev-parse", "HEAD").decode().strip()
    name = "%s:%s" % (commit, path)
    if int(git(folder, "cat-file", "-s", name)) > judge_lean.MAX_BYTES:
        raise Refused("the proof is larger than %d bytes" % judge_lean.MAX_BYTES)
    return git(folder, "cat-file", "blob", name), {"repository": repository, "commit": commit, "path": path}


def judge(family, n, kind, value, proof, env):
    """The judge runs as another user, who has no right and none of our environment."""
    user = env["JUDGE"]
    done = subprocess.run(
        ["sudo", "-u", user, "env", "-i", "HOME=/home/" + user, "PATH=/home/%s/.elan/bin:/usr/bin:/bin" % user,
         "python3", str(ROOT / "tools" / "judge_lean.py"), "--mathlib", env["MATHLIB"], "--value=" + value,
         family["id"], str(n), kind, str(proof)], stdout=subprocess.PIPE, cwd="/")
    return json.loads(done.stdout)


def say(text):
    """A proof may write anything in its messages. GitHub Actions obeys "::" at the start of a line, "##[" anywhere."""
    for line in str(text).splitlines():
        print("| " + "".join(c if c.isprintable() else " " for c in line).replace("##[", "## ["))


def main(env=os.environ, judge=judge):
    try:
        family, n, kind, value = the_claim(env)
        proof, source = the_proof(env["SOURCE"], env["REPOSITORY"], env["PROOF"])
    except Refused as e:
        say(e)
        return 1
    out = Path(env["OUT"])
    out.mkdir(mode=0o755)
    (out / "proof.lean").write_bytes(proof)
    verdict = judge(family, n, kind, value, out / "proof.lean", env)
    say("%s, n = %d, %s %s: %s" % (family["id"], n, kind, value, verdict["reason"]))
    say(verdict.get("details", ""))
    if verdict["accepted"] is not True:
        return 1 if verdict["accepted"] is False else 2
    toolchain = (ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    claim = certificates.make_claim(family, n, kind, value, proof, source, toolchain, verdict["reason"],
                                    datetime.now(timezone.utc).date().isoformat())
    (out / "claim.json").write_text(json.dumps(claim), encoding="utf-8")
    with open(env["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:  # all of them are made of plain letters and digits
        f.write("path=%s\nsha256=%s\nname=%s-%d-%s.certificate.json\n" % (source["path"], claim["proof"]["sha256"], family["id"], n, kind))
    return 0


if __name__ == "__main__":
    sys.exit(main())
