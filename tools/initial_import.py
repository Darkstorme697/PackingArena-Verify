"""Builds families.json and records/ from sources/ (first import, December 2026).

    python tools/initial_import.py NEW_FOLDER

The records of data/ have changed since, with the deposits: the import never writes there.

Inputs:
  sources/friedman/*.tsv            values shown on Erich's Packing Center, one table per reading
                                    (tools/read_friedman.py); the newest value counts
  sources/ellsworth/*.tsv           the same for squares in a square, on David Ellsworth's page
  sources/packomania/*.tsv          the same for circles in an octagon and in a domino, on Packomania
  sources/packomania/same/*.tsv     other circle packings that Packomania gives with the same value
  sources/squaremath/*.tsv          proofs and lower bounds of The Squares Project (CC BY 4.0) for squares in a square
  sources/minmax/*.json             certificates published by MinMax Arena (CC BY 4.0)
  sources/constructions/*.json      exact constructions written for Packing Arena
  sources/solver/*.json             coordinates computed by our solver for published values:
                                    the arrangement drawn for each of the other families
Only public records are imported. Every certificate is checked exactly before
it is written; the script stops on the first invalid one.
"""

import json
import os
import sys
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

from packing_verify.records import CREDIT_SLOTS, check_families, check_published, check_record, dumps, fills, value_interval  # noqa: E402

FRIEDMAN = "https://erich-friedman.github.io/packing/%s/"
MINMAX = "https://minmaxarena.com/en/problems/%s"
SQUARES_PROJECT = "https://squaremath.org/"

# The pages of the values: key of a link of the family, name, address (%s: the page of the family).
TABLES = {
    "friedman": ("friedman", "Erich's Packing Center", FRIEDMAN),
    "ellsworth": ("ellsworth", "David Ellsworth", "https://kingbird.myphotos.cc/packing/squares_in_squares.html"),
    "packomania": ("packomania", "Packomania", "https://www.packomania.com/%s"),
}

# id (the name of the page on Erich's Packing Center), piece, container, MinMax problem, logo n, why that n
FAMILIES = [
    ("squintri", "square", "triangle", "squares-in-triangle", 7,
     "Proved optimal (Hiroaki Hosono); rows of 4, 2 and 1 squares."),
    ("dominsqu", "domino", "square", "dominoes-in-square", 8,
     "Optimal (the dominoes fill the square); a pinwheel tiling."),
    ("linsqu", "l-tromino", "square", "ells-in-square", 12,
     "Optimal (the L's fill the square)."),
    ("triinsqu", "triangle", "square", "triangles-in-square", 7,
     "Side exactly 2; no optimality proof is known from 5 to 15 triangles."),
    ("peninsqu", "pentagon", "square", "pentagons-in-square", 5,
     "Smallest n from 5 to 15; no optimality proof is known in that range."),
    ("taninsqu", "tan", "square", "tans-in-square", 8,
     "Optimal (the tans fill the square)."),
]

# The other families: the shapes, and the name of the page when it is not the id.
SHORT = {"cir": "circle", "tri": "triangle", "squ": "square", "pen": "pentagon", "hex": "hexagon", "oct": "octagon",
         "tan": "tan", "dom": "domino", "l": "l-tromino"}
PAGES = {
    "cirinoct": "coc/coc.html", "cirindom": "crc_500/crc.html",
    "lintri": "Lintri", "linpen": "Linpen", "linhex": "Linhex", "linoct": "Linoct", "lintan": "Lintan",
    "lindom": "Lindom", "triinl": "triinL", "peninl": "peninL", "hexinl": "hexinL", "octinl": "octinL",
    "taninl": "taninL", "dominl": "dominL", "linl": "LinL",
}

# How a MinMax "radius" becomes our unit (the piece's size inside their unit
# container), and the field that holds the result.
MINMAX_UNIT = {
    "domino": ("Q", "{r}"),                                   # short side
    "l-tromino": ("Q", "{r}"),                                # cell side
    "tan": ("Q", "{r}"),                                      # leg
    "triangle": ("Q(sqrt3)", "{r}*sqrt(3)"),                  # side = 2 r sin 60
    "pentagon": ("Q(sin72)", "{r}*sqrt(10-2*sqrt(5))/2"),     # side = 2 r sin 36
    "square": ("Q(sqrt2,sqrt3)", "{r}*sqrt(2)"),              # side = 2 r sin 45 (triangle container)
}

EMPTY_CREDITS = dict.fromkeys(CREDIT_SLOTS)


def tables():
    """(family, n) -> the readings of its value, newest first: (site, day, columns)."""
    readings = {}
    for site in TABLES:
        for path in sorted(Path(ROOT, "sources", site).glob("*.tsv"), reverse=True):
            for line in path.read_text(encoding="utf-8").splitlines():
                if not line or line.startswith("#"):
                    continue
                fam, ns, *cols = line.split("\t")
                a, _, b = ns.partition("-")
                for n in range(int(a), int(b or a) + 1):
                    readings.setdefault((fam, n), []).append((site, path.stem, cols + [""] * (7 - len(cols))))
    return readings


def credit(name, date):
    return {"name": name, "date": date} if date else {"name": name}


def entry(fid, case, readings):
    """The newest value of a case, at its first reading."""
    e = None
    for site, day, (value, published, finder, found, prover, proved, note) in reversed(readings):
        if e and e["value"] == value:
            continue
        e = {"value": value}
        if published and not value.endswith("+"):
            e["published"] = published
        _, name, url = TABLES[site]
        if finder:
            e["found"] = credit(finder, found)
        if prover:
            e["proved"] = credit(prover, proved)
        if not finder and not prover:
            e["trivial"] = True
        if fills(case, value):
            e["fills"] = True
        e["sources"] = [{"name": name, "url": url % PAGES.get(fid, fid) if "%s" in url else url, "accessed": day}]
        if note:
            e["note"] = note
    return e


def same_on_packomania():
    """(family, n) -> (page, digits, day): the values that Packomania gives too."""
    out = {}
    for path in sorted(Path(ROOT, "sources", "packomania", "same").glob("*.tsv")):
        for line in path.read_text(encoding="utf-8").splitlines():
            if not line.startswith("#"):
                fam, n, page, digits = line.split("\t")
                out[(fam, int(n))] = page, digits, path.stem
    return out


def squares_project():
    """(family, n) -> [(what, number, name, date, link, day)...]: what The Squares Project adds."""
    out = {}
    for path in sorted(Path(ROOT, "sources", "squaremath").glob("*.tsv")):
        for line in path.read_text(encoding="utf-8").splitlines():
            if not line.startswith("#"):
                fam, n, *cols = line.split("\t")
                out.setdefault((fam, int(n)), []).append((*cols, path.stem))
    return out


def add_from_squares_project(key, n, best, credits, rows):
    """Who proved the best value optimal and which proof was checked, or else the best lower bound."""
    for what, number, name, date, link, day in rows:
        who = dict(credit(name, date), sources=[
            {"name": "The Squares Project", "url": SQUARES_PROJECT + "cases/%d.html" % n, "license": "CC BY 4.0", "accessed": day},
            {"name": "arXiv" if "arxiv.org" in link else "GitHub", "url": link}])
        if what == "lower bound":
            credits["lower_bound"] = dict(who, value=number)
        elif not agree(best["value"], number) or ("proved" in best) != (what != "optimal"):
            sys.exit("%s: The Squares Project proves %s; look at the record" % (key, number))
        elif what == "confirmed":
            credits["best_proof"] = who
        else:
            best["proved"] = who


def agree(value, digits):
    """Does a value agree with the digits read on another site?"""
    if not value.endswith("+"):
        return check_published(value, digits)
    (low, high), (other, _) = value_interval(value), value_interval(digits)
    return low <= other < high


def minmax_source(doc):
    return {"name": "MinMax Arena", "url": doc["url"], "id": doc["instanceId"], "license": doc["license"], "accessed": doc["readOn"]}


def minmax_certificate(doc, piece):
    field, unit = MINMAX_UNIT[piece]
    ans = doc["answer"]
    return {
        "field": field,
        "unit": unit.format(r=ans["radius"]),
        "side": "1",
        "placements": ans["placements"],
        "credit": {"name": doc["holder"], "sources": [minmax_source(doc)]},
    }


def load(folder):
    out = {}
    d = os.path.join(ROOT, "sources", folder)
    for name in sorted(os.listdir(d)):
        with open(os.path.join(d, name), encoding="utf-8") as f:
            out[name[:-5]] = json.load(f)
    return out


def families():
    """The families, in the order of the file, each with its MinMax problem or None."""
    for fid, piece, container, mm, logo_n, why in FAMILIES:
        yield {"id": fid, "piece": piece, "container": container, "logo_n": logo_n, "logo_reason": why,
               "links": {"friedman": FRIEDMAN % fid, "minmax": MINMAX % mm}}, mm
    drawn = dict(path.stem.split("-") for path in Path(ROOT, "sources", "solver").glob("*.json"))
    for c, container in SHORT.items():
        for p, piece in SHORT.items():
            fid = "%sin%s" % (p, c)
            if fid in drawn:
                link, _, url = TABLES[{"squinsqu": "ellsworth", "cirinoct": "packomania", "cirindom": "packomania"}.get(fid, "friedman")]
                yield {"id": fid, "piece": piece, "container": container, "logo_n": int(drawn[fid]),
                       "links": {link: url % PAGES.get(fid, fid) if "%s" in url else url}}, None


def main():
    if len(sys.argv) != 2 or os.path.exists(sys.argv[1]) or sys.argv[1].startswith("-"):
        sys.exit("usage: python tools/initial_import.py NEW_FOLDER")
    folder = sys.argv[1]
    readings, same, squares = tables(), same_on_packomania(), squares_project()
    also = {fid: page for (fid, _), (page, _, _) in same.items()}
    minmax = load("minmax")
    constructions = load("constructions")
    solver = load("solver")
    fams, count = [], 0
    _, packomania, address = TABLES["packomania"]
    for family, mm in families():
        if family["id"] in also:
            family["links"]["packomania"] = address % also[family["id"]]
        if any(fid == family["id"] for fid, _ in squares):
            family["links"]["squaremath"] = SQUARES_PROJECT
        fams.append(family)
        fid, piece, container = family["id"], family["piece"], family["container"]
        for n in sorted(n for f, n in readings if f == fid):
            case = {"piece": piece, "container": container, "n": n}
            best = entry(fid, case, readings[(fid, n)])
            key = "%s-%d" % (fid, n)
            if (fid, n) in same:
                page, digits, day = same.pop((fid, n))
                if not agree(best["value"], digits):
                    sys.exit("%s: %s, but %s on Packomania" % (key, best["value"], digits))
                best["sources"].append({"name": packomania, "url": address % page, "accessed": day})
            if key in solver:
                best["certificate"] = dict(solver[key]["certificate"], credit={"name": "Packing Arena"},
                                           note="Coordinates computed by Packing Arena's solver; same value to the digits shown.")
            if key in constructions:
                c = constructions[key]
                cert = dict(c["certificate"])
                if fid == "triinsqu" and n == 7:
                    src = minmax["p83-n7-v1"]
                    cert["credit"] = {"name": src["holder"], "sources": [minmax_source(src)]}
                    cert["note"] = c["note"]
                else:
                    cert["credit"] = {"name": "Packing Arena"}
                    cert["note"] = "Construction written for Packing Arena; it reaches the published value. " + c["note"]
                best["certificate"] = cert
            for doc in minmax.values():
                if doc["problem"] != mm or doc["instanceId"].split("-")[1] != "n%d" % n or key in constructions:
                    continue
                cert = minmax_certificate(doc, piece)
                if doc["holder"] == "Yanis Gomes" and fid != "triinsqu":
                    # A MinMax record that is the best published value: the certificate defines it.
                    old = best
                    best = {"value": "1/" + doc["answer"]["radius"]}
                    if old["value"].endswith("+") and check_published(best["value"], old["value"]):
                        best["published"] = old["value"]
                    best.update(found=credit(doc["holder"], doc["recordedAt"][:10]),
                                sources=[minmax_source(doc)] + (old["sources"] if "published" in best else []))
                    cert.pop("credit")
                    best["certificate"] = cert
                else:
                    cert["note"] = "Coordinates from MinMax Arena; same value to the digits shown."
                    best["certificate"] = cert
            credits = dict(EMPTY_CREDITS)
            if (fid, n) in squares:
                add_from_squares_project(key, n, best, credits, squares.pop((fid, n)))
            record = {"format": "packing-arena-record-1", "case": case, "best": best, "credits": credits}
            rep = check_record(record, key)
            if not rep.ok:
                sys.exit("%s: %s" % (key, rep.errors))
            out = os.path.join(folder, "records", fid)
            os.makedirs(out, exist_ok=True)
            with open(os.path.join(out, "%d.json" % n), "w", encoding="utf-8", newline="\n") as f:
                f.write(dumps(record))
            count += 1
            if "certificate" in best:
                print(key, "certificate:", "; ".join(rep.notes))
    if squares:
        sys.exit("read on The Squares Project, but not in the tables: %s" % sorted(squares))
    if same:
        sys.exit("read on Packomania, but not in the tables: %s" % sorted(same))
    doc = {"format": "packing-arena-families-1", "n_max": 1000, "families": fams}
    assert check_families(doc).ok
    with open(os.path.join(folder, "families.json"), "w", encoding="utf-8", newline="\n") as f:
        f.write(dumps(doc))
    print("ok: %d families, %d records" % (len(fams), count))


if __name__ == "__main__":
    main()
