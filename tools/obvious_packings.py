"""Write the obvious packings (packing_verify/obvious.py) of the records that they improve, or that have no packing,
and data/rows for the cases that have no record. Then give the other records what they say of them,
until nothing changes.

    python tools/obvious_packings.py [--data data] [--jobs 7] [family ...]

This is for a new family in families.json, once its cases have a record, or a larger n_max. A family takes up to an
hour of one processor. Then python -m packing_verify data/rows checks the packings in rows.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import carry_proofs  # noqa: E402
from packing_verify import lattices, obvious, row_search, rows, store  # noqa: E402
from packing_verify.records import is_exact, value_interval  # noqa: E402


def _descend(pool, piece, container, n_max):
    return [pool.submit(row_search.descend, piece, container, n_max, frame, k)
            for frame in row_search.frames(container) for k in range(row_search.STARTS)]


def _search(pool, families, n_max):
    """The long search of each family, None if it has none: every part of it on its own processor."""
    known = [family for family in families if obvious.searched(*family[1:]) is lattices]
    laid = {(piece, *job) for _folder, piece, container in known for job in lattices.jobs(piece, container)}
    laid = {job: pool.submit(lattices.explore, *job[:2], n_max, job[2]) for job in sorted(laid, key=str)}
    known = [family for family in families if obvious.searched(*family[1:]) is row_search]
    parts = [_descend(pool, *family[1:], n_max) for family in known]
    first = [pool.submit(row_search.settle, *family[1:], row_search.least([part.result() for part in some])) for family, some in zip(known, parts)]
    parts = []
    for (_folder, piece, container), some in zip(known, first):
        sizes = [0] + [size for size, *_how in some.result()[1:]]
        parts.append([pool.submit(row_search.finer, piece, container, sizes, frame, k)
                      for frame in row_search.frames(container) for k in range(row_search.PLACES)])
    found = {family: row_search.finish(one.result(), [part.result() for part in some]) for family, one, some in zip(known, first, parts)}
    for family in families:
        if obvious.searched(*family[1:]) is lattices:
            some = {}
            for where, frame in lattices.jobs(*family[1:]):
                some.setdefault(where, []).append(laid[family[1], where, frame].result())
            found[family] = lattices.finish(family[2], n_max, some)
    return [found.get(family) for family in families]


def _better(family, long, n_max):
    return list(obvious.better(family[0], obvious.packings(*family[1:], n_max, long)))


def _rows(folder, piece, container, long, n_max):
    """The file of data/rows of a family: the cases that have no record. An exact form on file stays, when the search
    only has the digits of the same size."""
    found, path = obvious.packings(piece, container, n_max, long), rows.path_of(folder)
    on_file = {p["n"]: p for p in json.loads(path.read_text(encoding="utf-8"))["packings"]} if path.is_file() else {}
    packings = []
    for n in range(1, n_max + 1):
        if not (folder / ("%d.json" % n)).is_file():
            new, old = {"n": n, **found[n][1]()}, on_file.get(n)
            stays = old and is_exact(old["side"]) and not is_exact(new["side"]) and float(value_interval(old["side"])[1]) < found[n][0] + 1e-9
            packings.append(old if stays else new)
    return {"format": rows.ROWS_FORMAT, "piece": piece, "container": container, "packings": packings}


def main(argv=None):
    ap = argparse.ArgumentParser(description="Write the obvious packings that improve a record.")
    ap.add_argument("--data", type=Path, default=ROOT / "data")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    ap.add_argument("family", nargs="*", help="all of them by default")
    args = ap.parse_args(argv)
    doc = json.loads((args.data / "families.json").read_text(encoding="utf-8"))
    families = [(args.data / "records" / f["id"], f["piece"], f["container"]) for f in doc["families"] if not args.family or f["id"] in args.family]
    with ProcessPoolExecutor(args.jobs) as pool:
        long = _search(pool, families, doc["n_max"])
        while True:  # what the records say of each other makes new ones, that may have an obvious packing too
            new = [one for some in pool.map(_better, families, long, [doc["n_max"]] * len(families)) for one in some]
            store.write(dict(new))
            for path, record in new:
                print(path.relative_to(args.data).as_posix(), record["best"]["value"])
            status = carry_proofs.main(["--data", str(args.data)])
            if status or not new:
                break
        filled = [(*family, some, doc["n_max"]) for family, some in zip(families, long) if obvious.knows(*family[1:])]
        for (folder, *_rest), packings in zip(filled, pool.map(_rows, *zip(*filled)) if filled else ()):
            path = rows.path_of(folder)
            if packings["packings"]:
                rows.write(path, packings)
            else:  # every case has a record
                path.unlink(missing_ok=True)
    return status


if __name__ == "__main__":
    sys.exit(main())
