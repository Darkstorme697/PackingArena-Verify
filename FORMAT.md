# Packing Arena data format

Version 1 (`packing-arena-record-1`, `packing-arena-submission-1`, `packing-arena-families-1`).

A **case** is a piece, a container and a number n: pack n identical pieces in
the smallest container. A **record file** holds the best known value of one
case, who found it, where it was published, its history, and the coordinates
(the **certificate**) when they are known.

## 1. Conventions

Pieces have unit size, as on Erich's Packing Center. The **value** of a packing
is the side of the container, in piece units. Smaller is better.

| piece        | unit size                          | reference point            | rest orientation (rotation 0)                     |
|--------------|------------------------------------|----------------------------|---------------------------------------------------|
| `square`     | side 1                             | centre                     | sides horizontal and vertical                     |
| `domino`     | 1 × 2 rectangle                    | centre                     | long side horizontal                              |
| `l-tromino`  | three unit squares in an L         | centre of its 2 × 2 box    | cells at bottom-left, bottom-right and top-left   |
| `triangle`   | equilateral, side 1                | centre                     | one vertex pointing right (+x), one side vertical |
| `pentagon`   | regular, side 1                    | centre                     | one vertex pointing right (+x), one side vertical |
| `tan`        | right isosceles triangle, legs 1   | centre of its 1 × 1 box    | right angle at bottom-left                        |

| container  | vertices for side s                              |
|------------|--------------------------------------------------|
| `square`   | (0, 0), (s, 0), (s, s), (0, s)                   |
| `triangle` | (0, 0), (s, 0), (s/2, s·√3/2) (equilateral)      |

A placement `{x, y, turn, quarter}` moves the reference point of the piece to
(x, y) and turns the piece about it, counterclockwise, by

    angle = quarter × 90° + 2·atan(turn)

`quarter` is 0, 1, 2 or 3 (default 0) and `turn` is the tangent of half the
remaining angle (default `"0"`). With a rational `turn`, cos and sin are
rational: cos = (1 − t²)/(1 + t²), sin = 2t/(1 + t²). This is the format of
MinMax Arena, and the rest orientations above are theirs, so their certificates
are read as they are (§ 7). Pieces are never mirrored: all six are symmetric.

Pieces may touch each other and the container. Their interiors must be
disjoint and they must lie in the closed container.

## 2. Numbers

Every number is a JSON **string**, never a JSON number, so that nothing is
rounded on the way:

    "0.128452388"   "3/7"   "-1/2"   "2 + 5*sqrt(2)/4"   "1/0.126145484"   "(3+3*sqrt(2))/2"

Grammar: integers and decimals (`12`, `0.5`, `.5`), `+ - * /`, parentheses and
`sqrt(...)`. No exponent notation, no implicit multiplication. Decimals are
read exactly: `"0.1"` is 1/10.

In a certificate, all numbers live in one **field**, declared by the
certificate. Square roots are allowed when the result is in that field.

| field              | contains                        | needed for                                  |
|--------------------|---------------------------------|---------------------------------------------|
| `Q`                | rationals                       | squares, dominoes, L's, tans in a square    |
| `Q(sqrt2)`         | a + b√2                         | e.g. 45° rotations (turn = √2 − 1)          |
| `Q(sqrt3)`         | a + b√3                         | triangles; the triangle container           |
| `Q(sqrt2,sqrt3)`   | rationals, √2, √3, √6 combined  | squares turned by 45° in a triangle         |
| `Q(sin72)`         | rationals, √5, √(10 ± 2√5)      | pentagons                                   |

Record **values** (§ 4) may use any expression, for example
`(3*sqrt(2)+sqrt(10)+2*sqrt(5+sqrt(5)))/8`; they are only evaluated with
rigorous rational intervals.

## 3. Certificate

```json
{
  "field": "Q",
  "unit": "1",
  "side": "4",
  "placements": [
    {"x": "1", "y": "1/2"},
    {"x": "7/2", "y": "1", "quarter": 1}
  ],
  "credit": {"name": "Someone", "sources": [{"name": "…", "url": "https://…"}]},
  "note": "free text"
}
```

* `field`: one of § 2 (default `Q`).
* `unit`: the length of one piece unit in the coordinates of this certificate
  (default `"1"`). All coordinates and `side` are in that frame; the value
  proved is `side / unit`. It lets a certificate written in another frame be
  kept verbatim: MinMax Arena uses a unit container and a `radius` (§ 7).
* `side`: the side of the container.
* `placements`: exactly n placements (§ 1).
* `credit`, `note`: who wrote these coordinates, when it is not the record
  holder (optional).

## 4. Record file

`data/records/<family>/<n>.json`:

```json
{
  "format": "packing-arena-record-1",
  "case": {"piece": "domino", "container": "square", "n": 27},
  "best": { "...": "an entry" },
  "history": [ "older entries, newest first" ],
  "credits": {
    "arrangement": null, "proof_idea": null, "first_lean_proof": null,
    "shortest_lean_proof": null, "regularization": null, "lower_bound": null
  }
}
```

An **entry**:

| key           | meaning                                                                                           |
|---------------|---------------------------------------------------------------------------------------------------|
| `value`       | an exact expression (`"2 + 5*sqrt(2)/4"`, `"1/0.126145484"`), or a published decimal ending in `+` (`"5.301+"`): the true value v then satisfies 5.301 ≤ v < 5.302, as on Erich's Packing Center |
| `published`   | for an exact value, the decimal shown by the source (`"3.76776+"`); checked against `value`        |
| `status`      | `trivial` (an obvious construction), `found` (found by `holder`), `proved` (proved optimal by `holder`) |
| `holder`      | the person credited by the source; `null` only for `trivial`                                       |
| `date`        | `YYYY`, `YYYY-MM` or `YYYY-MM-DD`, as precise as the source                                        |
| `sources`     | list of `{name, url, id, license, accessed, note}` (name required)                                 |
| `certificate` | the coordinates, when known (§ 3). Without it the site says "coordinates missing".               |
| `note`        | free text                                                                                          |

How a certificate is tied to the value of its entry (the packing check itself
has no tolerance):

* value exact, certificate side equal to it: the certificate realises the value
  exactly;
* value exact, certificate side larger by less than 10⁻⁶: coordinates rounded,
  for instance to nine decimals (shown as such on the site);
* value `"D+"`: the certificate side must lie in [D, D + one unit of the last digit);
* a certificate smaller than its value is an error: the value must be updated.

`credits` are the reserved credit slots of the case page (arrangement, idea of
the proof, first Lean proof, shortest Lean proof, regularisation — same value,
simpler arrangement —, best proved lower bound). They are all empty in
version 1; a filled slot is `{"name": …, "sources": […]}`.

## 5. Submission file

What a user deposits on the site:

```json
{
  "format": "packing-arena-submission-1",
  "case": {"piece": "tan", "container": "square", "n": 8},
  "certificate": { "...": "§ 3" },
  "comment": "optional"
}
```

The server runs this verifier on it. The site owner then checks the credit and
the history by hand before the record file is changed.

## 6. Families file

`data/families.json` lists the families shown on the site: `id`, `piece`,
`container`, `n_max`, `logo_n` (the n whose arrangement is the family logo) and
links to the source pages.

## 7. MinMax Arena certificates

MinMax Arena normalises the container to side 1 and gives a `radius`. To read
one of their answers, copy `placements` as they are, set `side` to `"1"` and
`unit` as follows (r is their radius):

| piece              | unit                          | field            |
|--------------------|-------------------------------|------------------|
| domino, L, tan     | `r`                           | `Q`              |
| triangle           | `r*sqrt(3)`                   | `Q(sqrt3)`       |
| pentagon           | `r*sqrt(10-2*sqrt(5))/2`      | `Q(sin72)`       |
| square in triangle | `r*sqrt(2)`                   | `Q(sqrt2,sqrt3)` |

(For regular polygons their radius is the circumradius.) Their data is
published under CC BY 4.0; every imported certificate cites its MinMax page.

## 8. What the verifier proves, and why

`valid` means proved, with exact arithmetic, that

1. every vertex of every piece lies in the closed container — and since the
   container is convex, that every piece lies in it;
2. any two pieces have disjoint interiors.

**Exact arithmetic.** A certificate's numbers are elements of a real number
field Q(α): polynomials in α with rational coefficients, where α is given by its
minimal polynomial and an isolating rational interval (checked when the program
starts). A number is zero exactly when all its coefficients are zero, since the
minimal polynomial is irreducible. The sign of a nonzero number is decided by
evaluating it on smaller and smaller rational intervals around α, with exact
rational arithmetic, until the result no longer contains zero; because the
number is not zero, this ends. No floating-point number takes part in any
decision. If a sign could not be decided (it never happens), the certificate is
refused: valid only when proved.

**Why the overlap test is complete.** Each piece is cut into convex parts (the
L into two rectangles, the others are convex). Two convex polygons have disjoint
interiors if and only if they can be separated by a line, and that line can be
chosen through an edge of one of them (the edges of their Minkowski difference
are parallel to their edges). So the program tries, for every edge of each
polygon, whether the other polygon lies entirely on its outer closed side: a
yes proves disjointness and a no on every edge proves an overlap. Two pieces
have disjoint interiors if and only if all their parts do: if the interiors met,
some part of one and some part of the other would meet on a set of positive
area. Boxes around the parts, with exact rational bounds, skip pairs that are
far apart; strictly separated boxes are a proof of disjointness by themselves.

**No tolerance.** Moving a piece by 10⁻⁴⁰ into another one makes the
certificate invalid (see `tests/test_verify.py`).
