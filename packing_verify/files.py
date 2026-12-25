"""The check of a file, whatever it is, and of many of them at a time.

Not in __main__.py: on Windows, the other processes could not find it there.
"""

from __future__ import annotations

import json
import multiprocessing
import os
from pathlib import Path

from . import certificates, rows
from .deposits import CONTRIBUTION_FORMAT, check_contribution
from .records import (FAMILIES_FORMAT, MAX_FILE_BYTES, RECORD_FORMAT, SUBMISSION_FORMAT, Report, check_case, check_families, check_record,
                      check_submission)

DATA = Path(__file__).resolve().parents[1] / "data"


def record_on_file(case):
    """The record of a case in the data that come with this program, or None."""
    if not check_case(Report(""), case) or not (DATA / "families.json").is_file():
        return None
    return rows.on_file(DATA, case)


def _in_rows(path):
    return os.path.basename(os.path.dirname(path)) == "rows"


def check_file(path):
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
        rep = check_record(doc, path)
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


def check_files(paths):
    """The report of each file, in the same order; many of them are shared between the processors."""
    few = len(paths) < 100
    if len(paths) < 2 or few and not any(map(_in_rows, paths)):
        return [check_file(p) for p in paths]
    with multiprocessing.Pool() as pool:
        return pool.map(check_file, paths, chunksize=1 if few else 8)
