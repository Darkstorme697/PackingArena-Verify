"""Command line: python -m packing_verify [--json] PATH...

Each PATH is a record file, a submission file, a contribution file, a certificate,
families.json, or a folder (checked recursively). The exit status is 0 only if
every file is valid. The signature of a certificate is not checked here, but by
tools/check_certificates.py.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path

from . import __version__, certificates
from .carry import problems
from .deposits import CONTRIBUTION_FORMAT, check_contribution
from .records import (FAMILIES_FORMAT, MAX_FILE_BYTES, RECORD_FORMAT, SUBMISSION_FORMAT, Report, check_families, check_record,
                      check_submission)


def check_file(path):
    rep = Report(path)
    try:
        if os.path.getsize(path) > MAX_FILE_BYTES:
            rep.error("", "file larger than %d bytes" % MAX_FILE_BYTES)
            return rep, None
        with open(path, encoding="utf-8") as f:
            doc = json.load(f)
    except (OSError, ValueError, RecursionError) as e:  # RecursionError: nested too deeply
        rep.error("", "cannot read JSON: %s" % e)
        return rep, None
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
        return rep, None
    if fmt == SUBMISSION_FORMAT:
        rep, _side = check_submission(doc, path)
        return rep, None
    if fmt == CONTRIBUTION_FORMAT:
        return check_contribution(doc, name=path), None
    if fmt == FAMILIES_FORMAT:
        return check_families(doc, path), None
    if isinstance(doc, dict) and "mediaType" in doc:
        try:
            claim = certificates.read(doc)
        except certificates.Invalid as e:
            rep.error("", str(e))
        else:
            expected = certificates.file_name(claim["case"], claim["kind"], claim["proof"]["sha256"])
            if os.path.basename(path) != expected:
                rep.error("", "file name should be %s" % expected)
        return rep, None
    rep.error("", "unknown format %s" % ascii(fmt)[:80])
    return rep, None


def files_under(paths):
    for p in paths:
        if os.path.isdir(p):
            for root, dirs, names in os.walk(p):
                dirs.sort()
                for n in sorted(names):
                    if n.endswith(".json"):
                        yield os.path.join(root, n)
        else:
            yield p


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m packing_verify", description="Exact checker for Packing Arena files.")
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--json", action="store_true", help="print one JSON report")
    ap.add_argument("--quiet", action="store_true", help="print failures only")
    ap.add_argument("--version", action="version", version=__version__)
    args = ap.parse_args(argv)

    reports = [check_file(p)[0] for p in files_under(args.paths)]
    for data in map(Path, args.paths):  # the records together, once each one is right
        if (data / "families.json").is_file() and all(r.ok for r in reports):
            together = Report(str(data))
            for problem in problems(data):
                together.error("", problem)
            reports += [] if together.ok else [together]
    bad = [r for r in reports if not r.ok]
    if args.json:
        json.dump({"version": __version__, "ok": not bad, "files": [r.to_json() for r in reports]}, sys.stdout, ensure_ascii=False, indent=1)
        sys.stdout.write("\n")
    else:
        for r in reports:
            if r.ok and args.quiet:
                continue
            print("%s  %s" % ("ok  " if r.ok else "FAIL", r.name))
            for e in r.errors:
                print("      " + e)
            if not args.quiet:
                for n in r.notes:
                    print("      " + n)
        print("%d file(s), %d invalid" % (len(reports), len(bad)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
