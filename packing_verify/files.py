"""The check of a file, whatever it is, and of many of them at a time.

Not in __main__.py: on Windows, the other processes could not find it there.
"""

from __future__ import annotations

import json
import multiprocessing
import os
import re
import subprocess
from pathlib import Path

from . import certificates, rows, store
from .deposits import CONTRIBUTION_FORMAT, check_contribution
from .records import (FAMILIES_FORMAT, MAX_FILE_BYTES, RECORD_FORMAT, SUBMISSION_FORMAT, Report, check_case, check_families, check_record,
                      check_submission)

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"


def record_on_file(case):
    """The record of a case in the data that come with this program, or None."""
    if not check_case(Report(""), case) or not (DATA / "families.json").is_file():
        return None
    return rows.on_file(DATA, case)


def _in_rows(path):
    return os.path.basename(os.path.dirname(path)) == "rows"


def check_file(path, among=()):
    """among: the files that are checked too. The packing of a record that is the one of another file, without
    some pieces, is then not looked at twice."""
    rep, most = Report(path), rows.MAX_BYTES if _in_rows(path) else MAX_FILE_BYTES
    try:
        if os.path.getsize(path) > most:
            rep.error("", "file larger than %d bytes" % most)
            return rep
        with open(path, encoding="utf-8") as f:
            doc = json.load(f)
    except (OSError, ValueError, RecursionError) as e:  # RecursionError: nested too deeply
        rep.error("", "cannot read JSON: %s" % e)
        return rep
    fmt = doc.get("format") if isinstance(doc, dict) else None
    if fmt == RECORD_FORMAT:
        try:
            other = store.other_path(path, doc)
            doc = store.whole(path, doc)
        except store.Missing as e:
            rep.error("best certificate", str(e))
            return rep
        rep = check_record(doc, path, fits=str(other) in among)
        case = doc.get("case") if isinstance(doc.get("case"), dict) else {}
        if isinstance(case.get("n"), int):
            parts = os.path.normpath(path).split(os.sep)
            if parts[-1] != "%d.json" % case["n"]:
                rep.error("", "file name should be %d.json" % case["n"])
        if rep.ok and certificates.lean_credits(doc):
            certificates.check_record_certificates(rep, doc, os.path.join(os.path.dirname(path), "..", "..", "certificates"))
        return rep
    if fmt == rows.ROWS_FORMAT:
        return check_rows(doc, path)
    if fmt == SUBMISSION_FORMAT:
        rep, _side = check_submission(doc, path)
        return rep
    if fmt == CONTRIBUTION_FORMAT:
        return check_contribution(doc, record_on_file(doc.get("case")), path)
    if fmt == FAMILIES_FORMAT:
        return check_families(doc, path)
    if isinstance(doc, dict) and "mediaType" in doc:
        try:
            claim = certificates.read(doc)
        except certificates.Invalid as e:
            rep.error("", str(e))
        else:
            expected = certificates.file_name(claim["case"], claim["kind"], claim["proof"]["sha256"])
            if os.path.basename(path) != expected:
                rep.error("", "file name should be %s" % expected)
        return rep
    rep.error("", "unknown format %s" % ascii(fmt)[:80])
    return rep


def check_rows(doc, name="rows"):
    """Every packing of a file of data/rows, as if it were a record. That takes a few minutes."""
    rep = Report(name)
    for packing in doc["packings"]:
        case = {"piece": doc["piece"], "container": doc["container"], "n": packing["n"]}
        for e in check_record(rows.record_of(case, packing)).errors:
            rep.error("n = %d" % packing["n"], e)
    return rep


def files_under(paths):
    """The files of a folder. Those of data/rows are left out of data: they have to be asked for."""
    for p in paths:
        if os.path.isdir(p):
            for root, dirs, names in os.walk(p):
                dirs[:] = sorted(d for d in dirs if d != "rows" or "families.json" not in names)
                for n in sorted(names):
                    if n.endswith(".json"):
                        yield os.path.join(root, n)
        else:
            yield p


def changed_since(commit, paths):
    """Those of these files that have to be checked if all of them were right at this commit. All of them
    when the verifier has changed since, or when git does not know the commit."""
    git = subprocess.run(["git", "-C", str(ROOT), "diff", "--name-only", "--no-renames", "-z", "--end-of-options", commit, "--"], capture_output=True)
    names = [name for name in git.stdout.decode("utf-8", "replace").split("\0") if name]
    if git.returncode or any(not name.startswith(("data/records/", "data/rows/", "data/certificates/", "tests/", "tools/", "sources/")) and not name.endswith(".md") for name in names):
        return paths
    changed = {ROOT / name for name in names}
    # A record rests on the certificates of its proofs, and on the file that has its coordinates.
    proofs = (re.fullmatch(r"data/certificates/([a-z]+)-([0-9]+)-.*", name) for name in names)
    changed |= {DATA / "records" / m[1] / (m[2] + ".json") for m in proofs if m}
    folders = {path.parent for path in changed}

    def is_new(path):
        if path in changed:
            return True
        if path.parent not in folders or path.parent.parent.name != "records":
            return False
        other = re.search(r'"first_of": ([0-9]{1,9})\b', path.read_text(encoding="utf-8"))
        return bool(other) and path.with_name(other[1] + ".json") in changed

    return [p for p in paths if is_new(Path(p).resolve())]


_among = frozenset()


def _start(among):
    global _among
    _among = among


def _check_one(path):
    return check_file(path, _among)


def check_files(paths):
    """The report of each file, in the same order; many of them are shared between the processors."""
    few, among = len(paths) < 100, frozenset(str(Path(p)) for p in paths)
    if len(paths) < 2 or few and not any(map(_in_rows, paths)):
        return [check_file(p, among) for p in paths]
    with multiprocessing.Pool(initializer=_start, initargs=(among,)) as pool:
        return pool.map(_check_one, paths, chunksize=1 if few else 8)
