"""Command line: python -m packing_verify [--json] PATH...

Each PATH is a record file, a submission file, a contribution file, a certificate,
families.json, or a folder (checked recursively, but for data/rows, which takes longer: give it by itself). The exit status is 0 only if
every file is valid. The signature of a certificate is not checked here, but by
tools/check_certificates.py.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import __version__, carry, fillings, rows
from .files import changed_since, check_files, files_under
from .records import Report


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m packing_verify", description="Exact checker for Packing Arena files.")
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--json", action="store_true", help="print one JSON report")
    ap.add_argument("--quiet", action="store_true", help="print failures only")
    ap.add_argument("--since", metavar="COMMIT", help="check only what has changed since this commit of git, where every file was right")
    ap.add_argument("--version", action="version", version=__version__)
    args = ap.parse_args(argv)

    paths = list(files_under(args.paths))
    if args.since:
        paths = changed_since(args.since, paths)
    reports = check_files(paths)
    for data in map(Path, args.paths):  # the records together, once each one is right
        if (data / "families.json").is_file() and all(r.ok for r in reports):
            together = Report(str(data))
            for problem in fillings.problems(data) + carry.problems(data) + rows.problems(data):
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
