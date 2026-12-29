# Packing Arena — verifier and data

This repository holds the public part of Packing Arena, a site that lists the
smallest container known for n identical pieces:

* `packing_verify/` — an **exact** verifier, in plain Python (standard library
  only, Python 3.10+). It decides whether a list of placements is a valid
  packing with exact arithmetic, without any tolerance: a valid answer proves
  that the pieces fit in the container.
* `data/` — the records: one JSON file per case (piece, container, n), with its
  value, who found it, who proved it optimal, sources and, when known, coordinates.
  Licence [CC BY 4.0](data/LICENSE.md).
* `FORMAT.md` — the file format and the conventions (unit pieces, value = size
  of the container, rest orientations, number syntax), and why the check is
  complete.
* `lean/` — the same cases as Lean statements, for proofs checked by a program:
  the definitions, how a proof is judged, and how GitHub certifies it for you
  ([lean/README.md](lean/README.md)).
* `sources/` — the tables of values published elsewhere that `tools/add_published.py` has put in
  `data/` since the first import, of December 2026 (its script and its tables are in the history of
  this repository).

## Use

```sh
python -m packing_verify data                 # check every record
python -m packing_verify data --since COMMIT  # only what has changed since a commit where all was right
python -m packing_verify my_packing.json      # check one file (record, submission or contribution)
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

A Lean proof (of optimality, or of a lower bound) is sent as a contribution file, with
the certificate that GitHub made for it: see `FORMAT.md` § 5 and `lean/README.md`.

`tools/add_deposit.py` turns a valid deposit into a change of its record file, and
`tools/change_name.py` puts the new name of a user on the packings that they have
published. Nobody has to run them: the database of the site starts `.github/workflows/deposits.yml`, which checks what
waits (`tools/check_deposits.py`), then `publish.yml`, which puts what is valid in the records and has the site built
(`tools/publish_deposits.py`). In between, the coordinates of a valid packing are in a private storage (`tools/storage.py`). The logs say how many deposits there were, and nothing of any of them. A proof about 16 circles in a square is also one about 8 circles
in a domino: `tools/add_deposit.py` gives it to all the records that it says something of
(`FORMAT.md` § 4).

## Families

Fourteen shapes, each as a piece and as a container, and two containers of a free shape, any ellipse and any
triangle, so 224 families. The shapes: circle, half and quarter of a circle,
equilateral triangle, square, regular pentagon, hexagon, heptagon and octagon, tan (right
isosceles triangle), domino (1 × 2 rectangle), L-tromino, T-tetromino (the letter T, four unit
squares) and X-pentomino (five). The site covers n = 1 to 1000. Beyond the cases of the sources, a case has a
record when a proof about another case says something of it (`FORMAT.md` § 4), or when the pieces fill
the container exactly. Nobody has to look for the second ones: no proof is accepted for them, and
`tools/fill_containers.py` writes their records from the shapes alone, for a new family too. For pieces
and containers made of unit squares, and for the tan as a container, `tools/obvious_packings.py` finds the
packings that are rows or a piece of a regular tiling, straight or sloped, with their exact size. It finds
rows of squares, dominoes, L's, T's and triangles in the other containers too, all in one direction or along
several sides of a tan or a rectangle. The other pieces are cut out of their densest regular arrangement, with a row of
it along a side of the container. Every case that nobody has worked on has one of these packings (`data/rows`). In any
ellipse and any triangle, whose area is what counts, it has the best packing of the circle, or of the triangle and
the tan (`packing_verify/free.py`).

## Sources and credit

* Values and credits from [Erich's Packing Center](https://erich-friedman.github.io/packing/)
  (Erich Friedman), read on 2026-12-21 and 2026-12-22; for squares in a square,
  from [David Ellsworth's page](https://kingbird.myphotos.cc/packing/squares_in_squares.html);
  for circles in a circle, a square, a regular polygon of 5 to 8 sides, a tan and a domino,
  up to 1000 when it has them, from [Packomania](https://www.packomania.com/) (Eckard Specht),
  which also gives the same values as Erich's page for the first ones (`sources/packomania`).
  Only facts are taken (values, names, dates); no picture.
* For circles in a triangle and in regular polygons of 5 to 8 sides, the
  [coordinates](https://zenodo.org/records/7574070) of Paolo Amore (*Circle packing in regular polygons*, 2023), under
  CC BY 4.0; in a triangle, the values of R. L. Graham and B. D. Lubachevsky
  ([1995](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1a1)), who published many of them first (`sources/amore`).
* For regular polygons of 3 to 7 sides in one another, the
  [public data](https://github.com/DominikKamp/Packing) of T. Berthold, D. Kamp, G. Mexi, S. Pokutta
  and I. Pólik, online since 2026-04-16; for one value, [Math Magic](https://erich-friedman.github.io/mathmagic/).
* The credit goes to the person who first published the value, on whatever site; then to
  whoever publishes a smaller one, by however little.
* For squares in a square, the packings of n = 51 to 1000, recent proofs and the best lower bounds from
  [The Squares Project](https://squaremath.org) (Joshua Levy,
  [repository](https://github.com/jlevy/squares)), whose records are under CC BY 4.0, read on
  2026-12-24: many of these packings improve every day.
  Only what it lists as verified is taken. n dominoes are 2n unit squares, and n
  L-trominoes 3n: the same proofs settle some of these cases, whose records say so.
* Certificates from [MinMax Arena](https://minmaxarena.com), published under
  CC BY 4.0, and the proofs it lists for dominoes, L-trominoes and tans in a square;
  each record cites its page.
* Most coordinates were tightened here by computation in December 2026, to about 10⁻¹⁰ or better, and
  replaced by exact ones where the contacts allow it. The `note` of a certificate says so when its
  coordinates come from somebody else.

## Français

Ce dépôt contient le vérificateur exact de Packing Arena (Python, bibliothèque
standard seulement, aucune tolérance : « valide » prouve que les pièces tiennent
dans le conteneur) et les données des records (licence CC BY 4.0). Le format est décrit dans `FORMAT.md`.

## Licences

Code: MIT (`LICENSE`), except `lean/Definitions.lean` and the statements made from it:
Apache License 2.0, as the definitions they come from. Data in `data/`: CC BY 4.0
(`data/LICENSE.md`).
