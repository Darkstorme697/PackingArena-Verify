# Packing Arena — verifier and data

This repository holds the public part of Packing Arena,
a site of records for packing identical pieces in the smallest container:

* `packing_verify/` — an **exact** verifier, in plain Python (standard library
  only, Python 3.10+). It decides whether a list of placements is a valid
  packing with exact arithmetic, without any tolerance: a valid answer is a
  proof.
* `data/` — the records: one JSON file per case (piece, container, n), with its
  value, holder, sources, history and, when known, coordinates. Licence
  [CC BY 4.0](data/LICENSE.md).
* `FORMAT.md` — the file format and the conventions (unit pieces, value = side
  of the container, rest orientations, number syntax), and why the check is
  complete.
* `sources/` and `tools/initial_import.py` — where the first data came from
  (values shown on Erich's Packing Center, certificates published on MinMax
  Arena, and a few exact constructions), and the script that built `data/`.

## Use

```sh
python -m packing_verify data                 # check every record
python -m packing_verify my_packing.json      # check one file (record or submission)
python -m packing_verify --json my_packing.json
python -m unittest discover -s tests          # the tests
```

A submission file looks like this (8 tans fill a 2 × 2 square):

```json
{
  "format": "packing-arena-submission-1",
  "case": {"piece": "tan", "container": "square", "n": 8},
  "certificate": {
    "field": "Q",
    "side": "2",
    "placements": [
      {"x": "1/2", "y": "1/2"}, {"x": "1/2", "y": "1/2", "quarter": 2},
      {"x": "3/2", "y": "1/2", "quarter": 1}, {"x": "3/2", "y": "1/2", "quarter": 3},
      {"x": "1/2", "y": "3/2", "quarter": 3}, {"x": "1/2", "y": "3/2", "quarter": 1},
      {"x": "3/2", "y": "3/2", "quarter": 2}, {"x": "3/2", "y": "3/2"}
    ]
  }
}
```

## Families (version 1)

Squares in a triangle; and in a square: dominoes, L-trominoes, equilateral
triangles, regular pentagons, tans. Values for n = 1 to 50.

## Sources and credit

* Values and credits from [Erich's Packing Center](https://erich-friedman.github.io/packing/)
  (Erich Friedman), read on 2026-12-21. Only facts are taken (values, names,
  dates); no picture.
* Certificates from [MinMax Arena](https://minmaxarena.com), published under
  CC BY 4.0; each one cites its page.

## Français

Ce dépôt contient le vérificateur exact de Packing Arena (Python, bibliothèque
standard seulement, aucune tolérance : « valide » veut dire « prouvé ») et les
données des records (licence CC BY 4.0). Le format est décrit dans `FORMAT.md`.

## Licences

Code: MIT (`LICENSE`). Data in `data/`: CC BY 4.0 (`data/LICENSE.md`).
