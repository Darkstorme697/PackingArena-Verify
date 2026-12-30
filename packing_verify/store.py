"""The record files, read and written.

The packing of a case is often the one of a case of more pieces, without its last ones. Its file then has
"first_of", the n of this other case, in place of the placements, so that they are written once (FORMAT.md § 4).
Only this module knows it: the other ones read and write whole records.

A case without a record may have an obvious packing in data/rows (rows.py). It leaves this file when the case gets a record.
"""

from __future__ import annotations

import json
import re
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

from .records import dumps
from .shapes import DIMENSIONS

SAME = ("field", "unit", "side", *(key for keys in DIMENSIONS.values() for key in keys))  # what two packings must have in common, besides their pieces


class Missing(ValueError):
    """The other file does not have these pieces."""


def certificate_of(record):
    best = record.get("best") if isinstance(record, dict) else None
    cert = best.get("certificate") if isinstance(best, dict) else None
    return cert if isinstance(cert, dict) else {}


def _with(record, old, new, value):
    """The record with another key in the certificate, at the same place."""
    cert = {new if k == old else k: value if k == old else v for k, v in certificate_of(record).items()}
    return dict(record, best=dict(record["best"], certificate=cert))


def completed(record, other):
    """The whole record. other: the one named by "first_of", as it is in its file."""
    cert, more, case = certificate_of(record), certificate_of(other), record.get("case")
    many, placements = cert["first_of"], more.get("placements")
    n = case.get("n") if isinstance(case, dict) else None
    if not isinstance(n, int) or "placements" in cert or not isinstance(placements, list) or len(placements) != many or many <= n:
        raise Missing("first_of: the record of n = %s does not have the coordinates of more pieces" % ascii(many)[:20])
    if other.get("case") != dict(case, n=many) or any(cert.get(k) != more.get(k) for k in SAME):
        raise Missing("first_of: the packing of n = %d has another container" % many)
    return _with(record, "first_of", "placements", placements[:n])


def other_path(path, record):
    """The file that has the coordinates of this one, or None when it has them."""
    if "first_of" not in certificate_of(record):
        return None
    many = certificate_of(record)["first_of"]
    if not isinstance(many, int) or isinstance(many, bool):
        raise Missing("first_of must be an integer")
    return Path(path).with_name("%d.json" % many)


@lru_cache(maxsize=4)
def _file(path, _changed):
    return json.loads(path.read_text(encoding="utf-8"))


def whole(path, record):
    """The whole record, of which this is the file."""
    other = other_path(path, record)
    if other is None:
        return record
    try:
        return completed(record, _file(other, other.stat().st_mtime_ns))
    except (OSError, json.JSONDecodeError):
        raise Missing("first_of: there is no file %s" % other.name) from None


def read(path):
    return whole(path, json.loads(path.read_text(encoding="utf-8")))


def _folder(folder):
    """{n: record as in its file}."""
    return {int(path.stem): json.loads(path.read_text(encoding="utf-8")) for path in folder.glob("*.json")}


def _completed(files):
    return {n: completed(r, files.get(certificate_of(r)["first_of"], {})) if "first_of" in certificate_of(r) else r for n, r in files.items()}


def read_folder(folder):
    """{n: whole record}: the records of a family."""
    return _completed(_folder(folder))


def outline_text(path):
    """What is written in a record file, but for its placements: they are nearly all of it, and most readers need none."""
    head, start, rest = path.read_bytes().partition(b'"placements": [')
    # No "]" in a placement: it only has numbers, written as records.py reads them.
    end = rest.find(b"]")
    if start and end < 0:
        raise ValueError("%s: its placements have no end" % path)
    return (head + start + rest[end:] if start else head).decode("utf-8")


def outlines(folder, see=None):
    """{n: record without its coordinates}: all the families are then read in a few seconds, and hold in memory.
    see: gets the text of each file, without them."""
    out = {}
    for path in folder.glob("*.json"):
        text = outline_text(path)
        if see:
            see(text)
        record = json.loads(text)
        for key in ("placements", "first_of"):
            certificate_of(record).pop(key, None)
        out[int(path.stem)] = record
    return out


def filled_in(path, record):
    """A record made from one of outlines(), with the coordinates that its file has. A whole one stays as it is."""
    cert = certificate_of(record)
    if not cert or "placements" in cert:
        return record
    return dict(record, best=dict(record["best"], certificate=certificate_of(read(path))))


def shared(records):
    """{n: the n that has its coordinates}, for the records that need not have them."""
    out, known = {}, defaultdict(list)
    for n in sorted(records, reverse=True):
        cert = certificate_of(records[n])
        if "placements" not in cert:
            continue
        same = known[tuple(cert.get(k) for k in SAME)]
        many = next((m for m, placements in same if placements[:n] == cert["placements"]), None)
        if many is None:
            same.append((n, cert["placements"]))
        else:
            out[n] = many
    return out


def rows_path(folder):
    """The file of the packings in rows of a family. folder: the one of its records."""
    return folder.parents[1] / "rows" / ("%s.json" % folder.name)


def read_rows(path):
    """The first line of a file of data/rows, and {n: the line of its packing}."""
    head, *lines, _end = path.read_text(encoding="utf-8").splitlines()
    out = {int(m[1]): line.rstrip(",") for line in lines if (m := re.match(r'\{"n":([0-9]+),', line))}
    if len(out) != len(lines):
        raise ValueError("%s: not one packing on each line" % path.name)
    return head, out


def write_rows(path, head, lines):
    """There is no file when every case has a record."""
    if lines:
        path.parent.mkdir(exist_ok=True)
        path.write_text(head + "\n" + ",\n".join(lines) + "\n]}\n", encoding="utf-8", newline="\n")
    else:
        path.unlink(missing_ok=True)


def write(new):
    """new: {path: whole record, or None for a case that has no record any more}. The other files of these
    families change when their coordinates have to move."""
    folders = defaultdict(dict)
    for path, record in new.items():
        folders[path.parent][int(path.stem)] = record
    for folder, changed in folders.items():
        files = _folder(folder)
        records = {n: r for n, r in {**_completed(files), **changed}.items() if r is not None}
        places = shared(records)
        folder.mkdir(parents=True, exist_ok=True)
        for n, record in records.items():
            many = places.get(n)
            if n in changed or many != certificate_of(files[n]).get("first_of"):
                text = dumps(record if many is None else _with(record, "placements", "first_of", many))
                (folder / ("%d.json" % n)).write_bytes(text.encode("utf-8"))
        for n in files.keys() - records.keys():
            (folder / ("%d.json" % n)).unlink()
        path, filled = rows_path(folder), {n for n, r in changed.items() if r and "best" in r}
        if path.is_file():
            head, lines = read_rows(path)
            if filled & lines.keys():
                write_rows(path, head, [line for n, line in lines.items() if n not in filled])
