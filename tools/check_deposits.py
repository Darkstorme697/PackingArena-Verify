"""Checks the deposits that wait on https://packingarena.pages.dev, with nobody at work.

Run by .github/workflows/deposits.yml, which the database of the site starts when something waits. For each deposit:
  0. a packing that is not smaller than the record any more is declined: the database refused such
     ones when they were sent, and the record has changed since. The coordinates of the other ones are read in the storage
     (storage.py), where the site has put them;
  1. the exact verifier checks it, in a program apart with a time limit (check_one.py), then compares it
     with the record; for a Lean proof, it also checks the signature of the certificate;
  2. a packing is tightened, and its exact form looked for, by the tool that the site gives to all
     (/tighten.mjs): what the verifier accepts takes the place of what was sent. That is most of the work, and is
     done already for those of the Submit page and of this tool, which then only has a look;
  3. those of a packing that is tighter now take the place of what was there, where the publication finds them;
  4. the database gets the result: "rejected" when there are errors, else "verified".
What is valid is checked again and published by another run (publish_deposits.py).

A run has three steps: "begin" says how many machines what waits is worth, "check" is what each of them does, and "end"
lets the database start what comes next. A machine goes on for ten minutes, on all its processors, with the deposits
that arrive meanwhile. Each one has its own deposits, by their numbers: one that two machines had would lose its
coordinates, as the second one would find it decided, and erase what it stored. The first machine then erases the files that
nobody needs any more, of the packings that were refused, replaced or taken back. The database says in which order:
the users take turns, the packings that are tight already come first, and those of a user from the most pieces to the
fewest. One that is no smaller than a valid one of more pieces is that one without some pieces: it is declined
unchecked, since add_deposit.py publishes it by itself. A deposit that could not be checked stays there, for another
run.

This repository is public, and so are the logs: they say how many deposits, and nothing of any of them. Why one could not be
checked goes to the database. The key below opens nothing but the functions check_... and publish_... of the database: to read
a deposit that waits, and to say what became of it.

Environment:
  SUPABASE_URL, SUPABASE_ANON_KEY   the address of the database and the key that every visitor of the site has
  CHECK_KEY                         secret of this repository; without it a run does nothing
  R2_BUCKET, R2_KEY, R2_SECRET      secrets of this repository: see storage.py
  TIGHTEN                           the file /tighten.mjs of the site
  VERIFY_REF                        commit of this repository, kept with each result until it is published
  MACHINE, MACHINES                 for "check": which one this is, from 0, and how many there are
Standard library only, but for the signatures: requirements-certificates.txt.
"""

import gzip
import http.client
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT)]

import storage  # noqa: E402
from packing_verify.free import HOLDS  # noqa: E402

CHECK_ONE = ROOT / "tools" / "check_one.py"
TIME_LIMIT_S = 60  # per step; 1,000 pentagons take about 10 s
TIGHTEN_LIMIT_S = 120  # the tool stops by itself before that
RUN_TIME_S = 600  # then what is valid is published, and the next run goes on
USER_TIME_S = 300  # of a processor; then a user comes after all the other ones
ERASED_AT_ONCE = 16  # each one waits for the network
FILES_AT_ONCE = 10  # asked for together; those that a run does not write are lost for the month
WORKERS = os.cpu_count() or 1
MOST_MACHINES = 8  # of the 20 that GitHub gives at once, which the other runs of the account need too
A_MACHINE_FOR = 100  # deposits that wait: the largest ones take ten minutes of four processors
IDLE_S = 60  # between GitHub and the database, a connection that says nothing for some minutes is lost, and nobody is told
OPEN = threading.local()


def request(function, **body):
    """The answer of a function of the database, as bytes. Each thread keeps its connection open: to open one takes several exchanges."""
    site = urllib.parse.urlsplit(os.environ["SUPABASE_URL"].rstrip("/") + "/rest/v1/rpc/")
    headers = {"apikey": os.environ["SUPABASE_ANON_KEY"], "Content-Type": "application/json", "Accept-Encoding": "gzip"}
    data = json.dumps(dict(body, key=os.environ["CHECK_KEY"])).encode()
    kept, OPEN.one = getattr(OPEN, "one", None), None
    if kept and time.monotonic() - OPEN.used > IDLE_S:
        kept.close()
        kept = None
    while True:
        one = kept or (http.client.HTTPSConnection if site.scheme == "https" else http.client.HTTPConnection)(site.netloc, timeout=60)
        try:
            one.request("POST", site.path + function, data, headers)
            r = one.getresponse()
            said = r.read()
            if r.getheader("Content-Encoding") == "gzip":
                said = gzip.decompress(said)
            break
        except (http.client.HTTPException, OSError) as e:
            one.close()
            if not kept or isinstance(e, TimeoutError):
                raise
            kept = None  # the other side had closed it: what is asked here can be asked twice
    OPEN.one, OPEN.used = one, time.monotonic()
    if r.status >= 300:
        raise urllib.error.HTTPError(site.geturl() + function, r.status, r.reason, r.headers, io.BytesIO(said))
    return said


def ask(function, **body):
    said = request(function, **body)
    return json.loads(said) if said else None


class TooLong(RuntimeError):
    pass


def without_keys(*others):
    # The deposits are texts of users, and the tool comes from the network: the keys are not for them.
    return {name: value for name, value in os.environ.items() if name.upper() not in ("CHECK_KEY", *others) and not name.upper().startswith(("SUPABASE_", "R2_"))}


class Child:
    """A program that answers each line with a line. It stays from one deposit to the next, but for one that breaks it."""

    def __init__(self, what, *command, env):
        self.what, self.command, self.env, self.process = what, command, env, None
        self.error = ""  # why it has stopped, as it says it

    def ask(self, line, limit_s):
        """None when the program stops without an answer."""
        if not self.process:
            self.words = tempfile.TemporaryFile()
            self.process = subprocess.Popen(self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.words, env=self.env)
        late = threading.Event()
        timer = threading.Timer(limit_s, lambda: (late.set(), self.process.kill()))
        timer.start()
        try:
            # A line break cannot be in a text of the answer: it is written \\n there.
            self.process.stdin.write(line.replace(b"\n", b" ") + b"\n")
            self.process.stdin.flush()
            answer = self.process.stdout.readline()
        except OSError:  # it has stopped already
            answer = b""
        finally:
            timer.cancel()
            timer.join()
        if late.is_set() or not answer:
            self.stop()
        if late.is_set():
            raise TooLong("%s took longer than %d s" % (self.what, limit_s))
        return answer or None

    def stop(self):
        if self.process:
            self.process.kill()
            self.process.communicate()
            self.process = None
            with self.words:
                self.words.seek(0)
                found = re.search(r"\w*Error: .*(\n.*)?", self.words.read(5000).decode(errors="replace"))
            self.error = found[0] if found else "no message"


def verifier():
    return sys.executable, "-I", str(CHECK_ONE)


def tightener():
    return "node", os.environ.get("TIGHTEN", "tighten.mjs"), "--lines"


def started(name, command, line, answer):
    """Without one of these programs, valid deposits would be rejected, and their content erased."""
    r = subprocess.run(command, input=line, capture_output=True, timeout=TIME_LIMIT_S, env=without_keys("GH_TOKEN"))
    if r.returncode or r.stdout.strip() != answer:
        raise RuntimeError("%s does not work: %s" % (name, (r.stderr.decode(errors="replace").strip().splitlines() or ["no message"])[-1][:300]))


class Tools:
    """The programs that one processor needs."""

    def __init__(self):
        self.verifier = Child("the verification", *verifier(), env=without_keys())  # it asks GitHub who owns a proof, with GH_TOKEN
        self.tightener = Child("the tightening", *tightener(), env=without_keys("GH_TOKEN"))

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.verifier.stop()
        self.tightener.stop()

    def run(self, step, sent):
        """A step of check_one.py."""
        said = self.verifier.ask(step.encode() + b" " + sent, TIME_LIMIT_S)
        answer, error, *here = json.loads(said) if said else (None, "no message")
        if here:  # the deposit stays there
            raise OSError("the verifier: " + here[0][:300])
        if error is not None:
            raise RuntimeError("verifier error: " + error[:300])
        return answer

    def tightened(self, sent):
        """The same packing in a smaller container, or with its exact form. None when there is nothing to gain.
        When the tool fails, so does the check, and the run says it: the deposit stays there."""
        said = self.tightener.ask(sent, TIGHTEN_LIMIT_S)
        if said is None:
            raise RuntimeError("the tool that tightens packings has stopped: " + self.tightener.error)
        return json.loads(said)


def examine(tools, sent):
    """The report of a deposit. No error means that it can be published."""
    try:
        rep = tools.run("check", sent)
    except RuntimeError as e:
        return {"errors": [str(e)], "notes": []}
    if not rep["errors"] and "side" in rep:
        try:
            rep.update(tools.run("compare", sent))
        except RuntimeError as e:  # the packing is valid all the same
            rep["compared"] = "unknown (%s)" % e
    elif not rep["errors"]:
        try:
            signature = tools.run("signature", sent)
        except TooLong:  # the network: the deposit stays there
            raise
        except RuntimeError as e:
            signature = {"errors": [str(e)]}
        if "unavailable" in signature:
            raise ConnectionError(signature["unavailable"])
        rep["errors"] = signature["errors"]
    return rep


def beaten(tools, sent):
    """The value of the record, when this packing is not smaller. Whatever else is wrong with it, examine() says it."""
    try:
        return tools.run("useless", sent)
    except RuntimeError:
        return None


class Room:
    """The files that a run may write in the storage. The database counts them: there is a number of them that costs nothing."""

    def __init__(self):
        self.left, self.lock = 0, threading.Lock()

    def take(self):
        with self.lock:
            if not self.left:
                if not ask("check_storage", files=FILES_AT_ONCE):
                    raise RuntimeError("the storage has had all the files that a month has for nothing")
                self.left = FILES_AT_ONCE
            self.left -= 1


def handle(row, tools, room):
    """The result of a deposit, or None for one that its user took back meanwhile."""
    def write(result, **more):
        return result if ask("check_write", deposit=row["id"], result=result, ref=os.environ.get("VERIFY_REF", ""), **more) else None

    def read():
        said = request("check_read", deposit=row["id"])
        if said != b"null" and not said.startswith(b'{"payload":'):  # not a fault of the deposit, whose content would be erased
            raise ValueError("the answer of the database is not a deposit")
        return json.loads(said)  # it takes neither long numbers nor a deep nesting

    deposit = read()
    if not deposit:
        return None
    if value := beaten(tools, json.dumps(deposit).encode()):
        return write("declined", note="the record of this case is %s now: this packing is not smaller" % value)
    if more := row.get("given"):
        return write("declined", note="your submission %d, with %d pieces, is not larger: without some of them, it is published for this case too, under your name"
                     % (more["id"], more["n"]))
    if kept := storage.takes(deposit["payload"]):
        deposit["payload"]["certificate"] = storage.get(row["id"])
        if deposit["payload"]["certificate"] is None:
            if not read():
                return None
            # It came without the site, or something is wrong here: the run fails, and what cannot be checked does not wait for ever.
            ask("check_failed", deposit=row["id"], why="its coordinates are not in the storage")
            write("declined", note="its coordinates did not arrive: send it again")
            return "failed"
    sent = json.dumps(deposit).encode()
    rep = examine(tools, sent)
    # Contacts that were rounded are put right as well: a packing with an error may become a valid one.
    better = tools.tightened(sent) if "side" in rep else None
    if better:
        again = examine(tools, json.dumps({"payload": better["payload"]}).encode())
        if not again["errors"] and (rep["errors"] or better["gains"]):
            again["notes"].append("tightened by the site")
            rep, deposit = again, better
            storage.put(row["id"], deposit["payload"]["certificate"], room.take)
    if rep["errors"]:
        return write("rejected", report=rep)
    if not kept:  # a proof
        return write("verified", report=rep)
    return write("verified", report=rep, certificate={k: v for k, v in deposit["payload"]["certificate"].items() if k != "placements"})


def gives(more, row):
    """Is the second packing the first one without some of its pieces, or larger than that? Of one user: another one may have been first."""
    if any(more[k] != row[k] for k in ("who", "family")) or more["n"] <= row["n"]:
        return False
    # Only for plain numbers, as in the database: the other ones are checked.
    sides = [r["side"] for r in (more, row)]
    return all(side and re.fullmatch(r"[0-9]{1,20}([.][0-9]{1,60})?", side) for side in sides) and Decimal(sides[0]) <= Decimal(sides[1])


class Records:
    """The records of the families that wait: git brings each folder when it is asked for. All of them are a gigabyte."""

    def __init__(self):
        families = json.loads((ROOT / "data" / "families.json").read_text(encoding="utf-8"))["families"]
        self.ids = {"%s %s" % (f["piece"], f["container"]): f["id"] for f in families}
        folders = self._git("ls-tree", "-d", "--name-only", "HEAD", "data/records/").split()
        self.missing = {Path(folder).name for folder in folders if not (ROOT / folder).is_dir()}

    def _git(self, *arguments):
        r = subprocess.run(["git", "-C", str(ROOT), *arguments], capture_output=True, text=True, env=without_keys("GH_TOKEN"))
        if r.returncode:
            raise RuntimeError("git %s: %s" % (arguments[0], (r.stderr.strip().splitlines() or ["no message"])[-1][:200]))
        return r.stdout

    def bring(self, families):
        """families: "piece container", as users have written them. A record may be the one of another container (packing_verify/free.py)."""
        parts = [family.partition(" ") for family in families]
        asked = {"%s %s" % (piece, one) for piece, _, container in parts for one in (container, *HOLDS.get(container, ()))}
        if new := sorted({self.ids[family] for family in asked & self.ids.keys()} & self.missing):
            self._git("sparse-checkout", "add", *("data/records/" + folder for folder in new))
            self.missing -= set(new)


class Queue:
    """What waits, for several threads."""

    def __init__(self, records, machine=0, machines=1):
        self.records = records
        self.machine, self.machines = machine, machines
        self.end, self.spent, self.next = time.monotonic() + RUN_TIME_S, Counter(), []
        self.begun, self.valid, self.failed = [], [], []  # what the processors are at, what they have found valid, and could not check
        self.results, self.lock = Counter(), threading.Lock()
        self.alone = False  # nobody waits but the users whose time is over

    def _late(self):
        """The users whose time is over."""
        return sorted(who for who, time_s in self.spent.items() if time_s >= USER_TIME_S)

    def _look(self):
        """Without them, who could fill the whole answer, unless nobody else waits."""
        late = self._late()
        for users in ([late] if late else []) + [[]]:
            self.alone = bool(late) and not users
            rows = ask("check_next", late=users, seen=[row["id"] for row in self.begun + self.failed], machine=self.machine, machines=self.machines)
            self.records.bring({row["family"] for row in rows})  # before any thread can take one of them
            self.next = rows
            if rows:
                break

    def take(self):
        """The next deposit, or None at the end."""
        with self.lock:
            if time.monotonic() >= self.end:
                return None
            if self.next and not self.alone and self.next[0]["who"] in self._late():
                self.next = []
            if not self.next:
                self._look()
            if not self.next:
                return None
            # One that may need no check waits for the one that says so, as long as there is something else to do.
            row = next((r for r in self.next if not any(gives(more, r) for more in self.begun)), self.next[0])
            self.next.remove(row)
            self.begun.append(row)
            return dict(row, given=next((more for more in self.valid if gives(more, row)), None))

    def done(self, row, time_s, result):
        with self.lock:
            self.begun = [r for r in self.begun if r["id"] != row["id"]]
            self.valid += [row] if result == "verified" else []
            self.failed += [row] if result == "failed" else []
            self.spent[row["who"]] += time_s
            self.results[result] += 1


def work(queue, room):
    """What each processor does."""
    with Tools() as tools:
        while row := queue.take():
            begun = time.monotonic()
            try:
                result = handle(row, tools, room) or "taken back"
            except Exception as e:  # whatever happens to one deposit, it stays there and the next ones are handled
                result = "failed"
                try:
                    ask("check_failed", deposit=row["id"], why="%s: %s" % (type(e).__name__, e))
                except Exception:  # it counts as one that was never tried
                    pass
            queue.done(row, time.monotonic() - begun, result)


def erase():
    """The files that nobody needs any more. The database names them until it knows that they are erased."""
    faults, gone = [], []

    def delete(deposit):
        if not faults:
            try:
                storage.delete(deposit)
                return deposit
            except Exception as e:
                faults.append(e)

    with ThreadPoolExecutor(ERASED_AT_ONCE) as pool:
        while named := ask("check_erase", erased=gone):
            if faults:
                raise faults[0]
            gone = [deposit for deposit in pool.map(delete, named) if deposit is not None]


def begin():
    """The machines that the run needs: none when nothing waits, or when the run is not for now."""
    waiting = ask("check_begin", scheduled=os.environ.get("GITHUB_EVENT_NAME") == "schedule")
    if waiting is None:
        print("The database starts the runs itself: nothing to do.")
        return []
    return list(range(min(MOST_MACHINES, -(-waiting // A_MACHINE_FOR))))


def check():
    started("the verifier", verifier(), b"", b"")
    started("the tool that tightens packings", tightener(), b"null\n", b"null")
    queue, room, stopped = Queue(Records(), int(os.environ["MACHINE"]), int(os.environ["MACHINES"])), Room(), 0
    with ThreadPoolExecutor(WORKERS) as pool:
        ends = [pool.submit(work, queue, room) for _ in range(WORKERS)]
    for end in ends:
        if e := end.exception():  # such as the database that does not answer: what is checked already can be published
            stopped += 1
            print("The run stopped before its end: %s" % type(e).__name__)
    if queue.machine == 0:
        try:
            erase()
        except Exception as e:  # the next run does it
            stopped += 1
            print("Files that nobody needs are still there: %s" % type(e).__name__)
    print("%d deposits: %d valid, %d refused, %d no smaller than another one, %d taken back meanwhile, %d that could not be checked" % (
        sum(queue.results.values()), *(queue.results[k] for k in ("verified", "rejected", "declined", "taken back", "failed"))))
    return 1 if stopped or queue.results["failed"] else 0


def main(step):
    key = os.environ.get("CHECK_KEY")
    if not key:
        print("There is no key: nothing to do.")
    if step == "begin":
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            print("machines=%s" % json.dumps(begin() if key else []), file=out)
    elif key and step == "check":
        return check()
    elif key and step == "end":
        ask("check_end")
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
