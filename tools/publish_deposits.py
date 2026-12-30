"""Publishes the valid deposits of https://packingarena.pages.dev, and the new names of those who made them, with nobody at work.

Run by .github/workflows/publish.yml, which the database of the site starts when something is valid:
    python tools/publish_deposits.py prepare FILE   puts them in data/, and what becomes of each one in FILE
    python tools/publish_deposits.py settle FILE    once the records are pushed: tells the database, which has the site built
    python tools/publish_deposits.py stop FILE WHY  instead, when they are not pushed: WHY is the file of what was said
    python tools/publish_deposits.py wait           until the site has these records

prepare: check_deposits.py has found these deposits valid, and has put the coordinates of the packings in the storage
(storage.py); add_deposit.py checks them again and changes the records, or says why not:
  * it is in the record now: "approved";
  * it brings nothing (larger than the record, already known...): "declined", with the reason;
  * a program cannot tell (a value below one that is proved, the name of somebody who is
    credited already...): "held", with the reason, for the owner of the site.
They go there together, since reading all the records takes longer than changing one. When it
stops on them, each half goes alone, down to the deposit that is the cause.
Before them, the users who have changed their name, or what they say of AI: change_name.py puts
it on all that they have published. When it cannot, the records keep the old name, and the reason goes to the last of these packings.
settle: writes these decisions in the database, with the name under which a packing is published, which its user keeps from
then on, and what the database refuses at once (limits.py). The storage then forgets their coordinates; the database takes back
those of a packing that is left to the owner, who looks there. A run that stops before that is done again by the next one:
add_deposit.py knows what it has published. What could not be written is left to the next run too: it does not stop
the rest, and the run fails at the end.
The site is built from this repository, when it is behind it: also after a build that failed, or a change made here by hand.

This repository is public, and so are the logs: they say how many deposits, and nothing of any of them. What went wrong goes to the
database. Same environment as check_deposits.py: the key opens the functions publish_... of the database too.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
import time
import traceback
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import storage  # noqa: E402
from check_deposits import ask, without_keys  # noqa: E402

BUILT = "https://packingarena.pages.dev/data/commit.txt"  # the commit of this repository that the site was built from
SITE_NEEDS = ("data", "lean/Definitions.lean")
AGENT = "PackingArena-Verify (+https://github.com/Darkstorme697/PackingArena-Verify)"  # the site refuses the name that Python gives by itself
TIME_LIMIT_S = 120
FILES_AT_ONCE = 16  # each one waits for the network
NO_ANSWER = "the storage does not answer"
NAMES_AT_ONCE = 10  # the database reads each packing again, in the 8 seconds that a query has
RUN_TIME_S = 900  # the deposits that are not checked by then are for the next run
WAIT_S = 20 * 60  # a build takes two minutes, once the ones before it are done
# The site knows these words (0010_refused_and_names.sql).
NAME_KNOWN, NAME_KEPT = "name already credited: ", "new name not published: "
NOT_BY_ITSELF = "it could not be published by itself: the site owner will look at it"
BY_EXIT_STATUS = {0: "approved", 1: "declined", 3: "held"}  # of add_deposit.py
problems = []  # for the database


def problem(text):
    problems.append(" ".join(text.split())[:300])


def last_line(r):
    return ((r.stderr or b"").decode(errors="replace").strip().splitlines() or ["no message"])[-1]


def tool(name, *arguments, limit_s=TIME_LIMIT_S):
    env = {name: value for name, value in without_keys().items() if not name.upper().startswith("GITHUB_")}  # it reads texts of users
    try:
        return subprocess.run([sys.executable, str(ROOT / "tools" / name), *arguments], capture_output=True, timeout=limit_s, env=env)
    except subprocess.TimeoutExpired as e:
        raise RuntimeError("stopped after %.0f s. Last message: %s" % (limit_s, last_line(e))) from None


def call(name, what, limit_s, *options):
    """A tool that changes the record files: its exit status, and what it says."""
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp, "what.json")
        file.write_text(json.dumps(what), encoding="utf-8")
        r = tool(name, str(file), *options, limit_s=limit_s)
    said = r.stdout.decode(errors="replace").strip()
    if r.returncode == 1 and not said.startswith("nothing changed: "):  # 1 is also the status of a crash
        raise RuntimeError(last_line(r))
    return r.returncode, said


def decision(exit_status, said):
    """(status, reason). The status is None for "try again later"."""
    return BY_EXIT_STATUS.get(exit_status), said.removeprefix("nothing changed: ")[:400]


def add(deposits, end):
    """What becomes of each one, in their order. At `end`, a time of time.monotonic(), those that are left wait."""
    left = end - time.monotonic()
    if left <= 0:
        return [(None, "no time was left")] * len(deposits)
    if len(deposits) == 1:
        try:
            return [decision(*call("add_deposit.py", deposits[0], TIME_LIMIT_S))]
        except Exception as e:  # whatever happens to one deposit, it goes to the owner and the next ones are handled
            problem("deposit %d: %s" % (deposits[0]["id"], e))
            return [("held", NOT_BY_ITSELF)]
    try:  # half of the time to check them: the other half is for the two halves, should it stop
        _status, said = call("add_deposit.py", deposits, left + TIME_LIMIT_S, "--seconds", str(left / 2))
        return [decision(*one) for one in json.loads(said)]
    except Exception as e:  # nothing is changed
        problem("%d deposits together: %s" % (len(deposits), e))
    half = len(deposits) // 2
    return add(deposits[:half], end) + add(deposits[half:], end)


def valid_deposits():
    """Those that publish_begin has chosen, in the order of their arrival: for the same value, the first one gets the credit."""
    rows = []
    while more := ask("publish_next", after=rows[-1]["id"] if rows else 0):
        rows += more
    return rows


def stored(row):
    """Are its coordinates in the storage? Those of a packing that was left to the owner are back in the database."""
    return row["payload"]["format"] == "packing-arena-submission-1" and "placements" not in row["payload"]["certificate"]


def complete(row):
    """The payload with its coordinates. None when the storage has not those that were found valid."""
    if not stored(row):
        return row["payload"]
    certificate = storage.get(row["id"])
    if not certificate or {k: v for k, v in certificate.items() if k != "placements"} != row["payload"]["certificate"]:
        problem("deposit %d: its coordinates are not in the storage" % row["id"])
        return None
    return dict(row["payload"], certificate=certificate)


def payloads(rows):
    """Those of the first rows, in their order: when the storage does not answer for one, it waits with all that came after it,
    and the run fails once the first ones are published."""
    with ThreadPoolExecutor(FILES_AT_ONCE) as pool:
        asked, found = [pool.submit(complete, row) for row in rows], []
        for row, one in zip(rows, asked):
            try:
                found.append(one.result())
            except Exception as e:
                problem("deposit %d: %s, %s: %s" % (row["id"], NO_ANSWER, type(e).__name__, e))
                pool.shutdown(cancel_futures=True)
                break
    return found


def change_names():
    decisions = []
    for row in ask("publish_names"):
        last = row["deposits"][-1]["id"]
        try:
            status, reason = decision(*call("change_name.py", {"name": row["name"], "confirmed_names": row["names"], "deposits": row["deposits"]}, TIME_LIMIT_S))
        except Exception as e:  # as for a deposit
            problem("name of the account of deposit %d: %s" % (last, e))
            status, reason = "held", NOT_BY_ITSELF
        decisions.append({"id": last, "who": row["who"], "name": row["name"], "status": status, "reason": reason, "renamed": row["deposits"]})
    return decisions


def prepare():
    end, decisions = time.monotonic() + RUN_TIME_S, change_names()
    published = [(d["who"], d["name"]) for d in decisions if d["status"] == "approved"]  # not in the database yet
    rows, whole = valid_deposits(), []
    for row, payload in zip(rows, payloads(rows)):
        if payload:
            whole.append(dict(row, stored=stored(row), payload=payload))
        else:
            decisions.append({"id": row["id"], "status": "held", "reason": NOT_BY_ITSELF, "name": row["name"], "ai": row["ai"]})
    rows = whole
    deposits = [{"id": row["id"], "created_at": row["created_at"], "payload": row["payload"], "display_name": row["name"], "user": row["who"], "ai": row["ai"],
                 "confirmed_names": row["names"] + [name for who, name in published if who == row["who"]]} for row in rows]
    for row, (status, reason) in zip(rows, add(deposits, end) if deposits else []):
        if status:
            # A proof has no name here, and what was there already may be older than the name of today.
            there = status == "approved" and reason.endswith(": already there")
            back = {"certificate": row["payload"]["certificate"]} if row["stored"] and status == "held" else {}
            decisions.append({"id": row["id"], "status": status, "reason": reason, "name": None if there else row["name"], "ai": row["ai"], "stored": row["stored"], **back})
    return decisions


def settle_name(d):
    if d["status"] == "approved":
        for i in range(0, len(d["renamed"]), NAMES_AT_ONCE):
            ask("publish_name", name=d["name"], deposits=d["renamed"][i:i + NAMES_AT_ONCE])
    else:
        ask("publish_name", name=d["name"], deposits=d["renamed"], kept=d["reason"] if d["reason"].startswith(NAME_KNOWN) else NAME_KEPT + d["reason"])


def forget(deposit):
    try:
        storage.delete(deposit)
    except Exception as e:  # it erases by itself what is a month old
        problem("deposit %d: %s, %s: %s" % (deposit, NO_ANSWER, type(e).__name__, e))


def settled(d):
    try:
        if d.get("renamed"):
            settle_name(d)
        else:
            back = {"certificate": d["certificate"]} if "certificate" in d else {}
            ask("publish_write", deposit=d["id"], result=d["status"], note=d["reason"], name=d["name"], ai=d["ai"], **back)
            if d.get("stored"):
                forget(d["id"])
        return True
    except Exception as e:  # the next run does it again
        problem("deposit %d could not be written, %s: %s" % (d["id"], type(e).__name__, e))
        return False


def settle(decisions):
    """Is everything written? The deposits first: a new name may take long."""
    with ThreadPoolExecutor(8) as pool:  # each one waits for the network
        deposits = list(pool.map(settled, [d for d in decisions if not d.get("renamed")]))
    return all(deposits + [settled(d) for d in decisions if d.get("renamed")])


def send_limits():
    """What the database refuses at once, from the records."""
    r = tool("limits.py")
    if r.returncode:
        raise RuntimeError(last_line(r)[:300])
    ask("publish_limits", **json.loads(r.stdout))


def git(*arguments):
    return subprocess.run(["git", "-C", str(ROOT), *arguments], capture_output=True, text=True, timeout=TIME_LIMIT_S)


def behind():
    """Has something that the site needs changed here since the commit that it was built from? When nobody can tell, it is built once more."""
    page = urllib.request.Request("%s?at=%d" % (BUILT, time.time()), headers={"User-Agent": AGENT})  # not the answer that is kept for a while
    try:
        with urllib.request.urlopen(page, timeout=30) as r:
            commit = r.read(100).decode().strip()
    except (OSError, ValueError):
        return True
    if not re.fullmatch("[0-9a-f]{40}", commit):
        return True
    git("fetch", "--quiet", "origin", "main")
    if git("merge-base", "--is-ancestor", "HEAD", commit).returncode == 0:  # this one, or one that came after it
        return False
    if git("cat-file", "-e", commit + "^{commit}").returncode:  # the checkout holds the last one only
        git("fetch", "--quiet", "--depth=1", "origin", commit)
    return git("diff", "--quiet", commit, "HEAD", "--", *SITE_NEEDS).returncode != 0


def output(name, value):
    """A value for the next steps of the workflow."""
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
        f.write("%s=%s\n" % (name, value))


def do_prepare(file):
    if not os.environ.get("CHECK_KEY"):
        print("There is no key: nothing to do.")
        return 0
    if not ask("publish_begin", scheduled=os.environ.get("GITHUB_EVENT_NAME") == "schedule"):
        print("The database starts the runs itself: nothing to do.")
        return 0
    decisions = prepare()
    file.write_text(json.dumps({"decisions": decisions, "problems": problems}), encoding="utf-8")
    count = Counter(d["status"] for d in decisions)
    print("%d valid deposits or names: %d published, %d that bring nothing, %d left to the owner" % (len(decisions), *(count[s] for s in BY_EXIT_STATUS.values())))
    output("run", "true")
    output("held", count["held"])
    return 0


def do_settle(file):
    known = json.loads(file.read_text(encoding="utf-8"))
    problems.extend(known["problems"])
    written, late = settle(known["decisions"]), behind()
    try:
        send_limits()
    except Exception as e:  # the next run sends them
        problem("the limits were not sent, %s: %s" % (type(e).__name__, e))
        written = False
    build = ask("publish_end", behind=late, failures=problems)
    output("build", "true" if build else "false")
    if late and not build:
        print("The site is behind these records, and the database has not asked for a build.")
    if not written:
        print("Something could not be written in the database, which says what.")
    silent = any(NO_ANSWER in p for p in problems)
    if silent:
        print("The storage did not answer: valid deposits may still wait, or published ones be still there.")
    return 0 if written and not silent and (build or not late) else 1


def do_stop(file, why):
    """The deposits still wait, and the next run tries again."""
    known = json.loads(file.read_text(encoding="utf-8"))
    said = why.read_text(encoding="utf-8", errors="replace").strip().splitlines() if why.is_file() else []
    problem("nothing was published: " + (" | ".join(said[-5:]) or "the records could not be pushed"))
    problems.extend(known["problems"])
    ask("publish_end", behind=False, failures=problems)
    return 0


def do_wait():
    end = time.monotonic() + WAIT_S
    while behind():
        if time.monotonic() >= end:
            print("The site does not have these records: its last build may have failed. It still shows the ones before.")
            return 1
        time.sleep(15)
    print("The site has these records.")
    return 0


def main(argv):
    step = {"prepare": do_prepare, "settle": do_settle, "stop": do_stop, "wait": do_wait}[argv[0]]
    try:
        return step(*map(Path, argv[1:]))
    except Exception as e:  # its message may hold what a user has written: it is for the database, if it answers
        problem("%s: %s: %s" % (argv[0], type(e).__name__, e))
        print("%s, line %s" % (type(e).__name__, ", ".join(str(at.lineno) for at in traceback.extract_tb(e.__traceback__) if at.filename == __file__)))
    if step != do_wait:
        try:
            ask("publish_end", behind=False, failures=problems)
        except Exception as e:
            print("The database was not told: %s" % type(e).__name__)
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
