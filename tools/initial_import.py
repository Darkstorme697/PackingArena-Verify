"""Builds data/families.json and data/records/ from sources/ (first import, 2026-12-21).

    python tools/initial_import.py

Inputs:
  sources/friedman/2026-12-21.tsv   values shown on Erich's Packing Center
  sources/minmax/*.json             certificates published by MinMax Arena (CC BY 4.0)
  sources/constructions/*.json      exact constructions written for Packing Arena
Only public records are imported. Every certificate is checked exactly before
it is written; the script stops on the first invalid one.
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

from packing_verify.records import check_families, check_published, check_record, dumps  # noqa: E402

ACCESSED = "2026-12-21"
FRIEDMAN = "https://erich-friedman.github.io/packing/%s/"
MINMAX = "https://minmaxarena.com/en/problems/%s"

# id, piece, container, Friedman page, MinMax problem, logo n, why that n
FAMILIES = [
    ("squares-in-triangle", "square", "triangle", "squintri", "squares-in-triangle", 7,
     "Proved optimal (Hiroaki Hosono); rows of 4, 2 and 1 squares."),
    ("dominoes-in-square", "domino", "square", "dominsqu", "dominoes-in-square", 8,
     "Optimal (the dominoes fill the square); a pinwheel tiling."),
    ("l-trominoes-in-square", "l-tromino", "square", "linsqu", "ells-in-square", 12,
     "Optimal (the L's fill the square)."),
    ("triangles-in-square", "triangle", "square", "triinsqu", "triangles-in-square", 7,
     "Side exactly 2; no optimality proof is known from 5 to 15 triangles."),
    ("pentagons-in-square", "pentagon", "square", "peninsqu", "pentagons-in-square", 5,
     "Smallest n from 5 to 15; no optimality proof is known in that range."),
    ("tans-in-square", "tan", "square", "taninsqu", "tans-in-square", 8,
     "Optimal (the tans fill the square)."),
]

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

EMPTY_CREDITS = {k: None for k in ("arrangement", "proof_idea", "first_lean_proof", "shortest_lean_proof", "regularization", "lower_bound")}


def friedman_rows():
    rows = {}
    with open(os.path.join(ROOT, "sources", "friedman", "2026-12-21.tsv"), encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t") + [""] * 8
            fam, ns, value, published, status, holder, date, note = cols[:8]
            a, _, b = ns.partition("-")
            for n in range(int(a), int(b or a) + 1):
                rows[(fam, n)] = dict(value=value, published=published or None, status=status,
                                      holder=holder or None, date=date or None, note=note or None)
    return rows


def friedman_entry(fid, page, row):
    e = {"value": row["value"]}
    if row["published"] and not row["value"].endswith("+"):
        e["published"] = row["published"]
    e.update(status=row["status"], holder=row["holder"], date=row["date"],
             sources=[{"name": "Erich's Packing Center", "url": FRIEDMAN % page, "accessed": ACCESSED}])
    if row["note"]:
        e["note"] = row["note"]
    return e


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


def main():
    rows = friedman_rows()
    minmax = load("minmax")
    constructions = load("constructions")
    fams = []
    for fid, piece, container, page, mm, logo_n, why in FAMILIES:
        fams.append({"id": fid, "piece": piece, "container": container, "n_max": 50, "logo_n": logo_n, "logo_reason": why,
                     "links": {"friedman": FRIEDMAN % page, "minmax": MINMAX % mm}})
        for n in range(1, 51):
            case = {"piece": piece, "container": container, "n": n}
            best = friedman_entry(fid, page, rows[(fid, n)])
            history = []
            key = "%s-%d" % (fid, n)
            if key in constructions:
                c = constructions[key]
                cert = dict(c["certificate"])
                if fid == "triangles-in-square" and n == 7:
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
                if doc["holder"] == "Yanis Gomes" and fid != "triangles-in-square":
                    # A MinMax record that is the best published value: the certificate defines it.
                    old = best
                    best = {"value": "1/" + doc["answer"]["radius"]}
                    if old["value"].endswith("+") and check_published(best["value"], old["value"]):
                        best["published"] = old["value"]
                    else:
                        history.append(old)
                    best.update(status="found", holder=doc["holder"], date=doc["recordedAt"][:10],
                                sources=[minmax_source(doc)] + (old["sources"] if "published" in best else []))
                    cert.pop("credit")
                    best["certificate"] = cert
                else:
                    cert["note"] = "Coordinates from MinMax Arena; same value to the digits shown."
                    best["certificate"] = cert
            record = {"format": "packing-arena-record-1", "case": case, "best": best, "history": history, "credits": dict(EMPTY_CREDITS)}
            rep = check_record(record, key)
            if not rep.ok:
                sys.exit("%s: %s" % (key, rep.errors))
            out = os.path.join(ROOT, "data", "records", fid)
            os.makedirs(out, exist_ok=True)
            with open(os.path.join(out, "%d.json" % n), "w", encoding="utf-8", newline="\n") as f:
                f.write(dumps(record))
            if "certificate" in best:
                print(key, "certificate:", "; ".join(rep.notes))
    families = {"format": "packing-arena-families-1", "families": fams}
    assert check_families(families).ok
    with open(os.path.join(ROOT, "data", "families.json"), "w", encoding="utf-8", newline="\n") as f:
        f.write(dumps(families))
    print("ok: %d families, %d records" % (len(fams), 50 * len(fams)))


if __name__ == "__main__":
    main()
