# Packing Arena data format

Version 1 (`packing-arena-record-1`, `packing-arena-submission-1`,
`packing-arena-contribution-1`, `packing-arena-families-1`, `packing-arena-rows-1`).

A **case** is a piece, a container and a number n: pack n identical pieces in
a container as small as possible. A **record file** holds the best known value of one
case, who found it, where it was published, and the coordinates (the
**certificate**) when they are known.

## 1. Conventions

The same fourteen shapes serve as pieces and as containers. Pieces have unit size,
as on Erich's Packing Center. The container is the unit shape enlarged s times,
and s is the **value** of the packing: the radius of a circle, the side of a
regular polygon, the leg of a tan, the short side of a domino, the side of the
squares of an L, a T or an X. Smaller is better.

| shape        | unit size                          | reference point            | rest orientation (rotation 0)                     |
|--------------|------------------------------------|----------------------------|---------------------------------------------------|
| `circle`     | radius 1                           | centre                     | none: a rotation is allowed and changes nothing   |
| `semicircle` | half of a disc of radius 1         | centre of the disc         | straight side at the bottom                       |
| `quarter-circle` | quarter of a disc of radius 1  | centre of the disc         | right angle at bottom-left                        |
| `triangle`   | equilateral, side 1                | centre                     | one vertex pointing right (+x), one side vertical |
| `square`     | side 1                             | centre                     | sides horizontal and vertical                     |
| `pentagon`   | regular, side 1                    | centre                     | one vertex pointing right (+x), one side vertical |
| `hexagon`    | regular, side 1                    | centre                     | one vertex pointing right (+x), two sides horizontal |
| `heptagon`   | regular, side 1                    | centre                     | one vertex pointing right (+x), one side vertical |
| `octagon`    | regular, side 1                    | centre                     | two sides horizontal, two vertical                |
| `tan`        | right isosceles triangle, legs 1   | centre of its 1 × 1 box    | right angle at bottom-left                        |
| `domino`     | 1 × 2 rectangle                    | centre                     | long side horizontal                              |
| `l-tromino`  | three unit squares in an L         | centre of its 2 × 2 box    | cells at bottom-left, bottom-right and top-left   |
| `t-tetromino` | four unit squares in a T          | middle of its bar of three | bar on top, like the letter                       |
| `x-pentomino` | five unit squares in a +          | centre                     | sides horizontal and vertical                     |

| container   | for the value s                                                              |
|-------------|------------------------------------------------------------------------------|
| `circle`    | centre (0, 0), radius s                                                      |
| `semicircle` | the part of this disc where y ≥ 0                                           |
| `quarter-circle` | the part of this disc where x ≥ 0 and y ≥ 0                             |
| `triangle`  | (0, 0), (s, 0), (s/2, s·√3/2)                                                |
| `square`    | (0, 0), (s, 0), (s, s), (0, s)                                               |
| `pentagon`  | centre (0, 0), side s, bottom side horizontal                                |
| `hexagon`   | centre (0, 0), side s, bottom side horizontal                                |
| `heptagon`  | centre (0, 0), side s, bottom side horizontal                                |
| `octagon`   | centre (0, 0), side s, bottom side horizontal                                |
| `tan`       | (0, 0), (s, 0), (0, s)                                                       |
| `domino`    | (0, 0), (2s, 0), (2s, s), (0, s)                                             |
| `l-tromino` | (0, 0), (2s, 0), (2s, s), (s, s), (s, 2s), (0, 2s)                           |
| `t-tetromino` | the X without its upper square: y at most s/2                              |
| `x-pentomino` | centre (0, 0), sides horizontal and vertical: |x| and |y| at most 3s/2, one of them at most s/2 |

Two more containers, never pieces, have a free shape: any ellipse and any triangle. What counts is
their area. A certificate says which one it is by one or two more lengths:

| container      | value s                                    | more lengths    | the container                                    |
|----------------|--------------------------------------------|-----------------|--------------------------------------------------|
| `any-ellipse`  | product of the half axes: the area over π  | `axis`          | (x/axis)² + (y·axis/s)² ≤ 1                      |
| `any-triangle` | the area                                   | `base`, `foot`  | (0, 0), (base, 0), (foot, 2s/base)               |

A circle is an ellipse, an equilateral triangle and a tan are triangles. So each of their packings is one in a
free container, by the same people: a case of these containers has a record file only for a smaller packing,
or for what is proved of it, and `packing_verify/free.py` reads the others from there. Their value is then written as the
square of the other one: a circle of radius `1+sqrt(2)` is an ellipse of value `(1+sqrt(2))*(1+sqrt(2))`.

A placement `{x, y, turn, quarter}` moves the reference point of the piece to
(x, y) and turns the piece about it, counterclockwise, by

    angle = quarter × 90° + 2·atan(turn)

`quarter` is 0, 1, 2 or 3 (default 0) and `turn` is the tangent of half the
remaining angle (default `"0"`). With a rational `turn`, cos and sin are
rational: cos = (1 − t²)/(1 + t²), sin = 2t/(1 + t²). This is the format of
MinMax Arena, and the rest orientations of the six pieces that they have are
theirs, so their certificates are read as they are (§ 7). Pieces are never
mirrored: all fourteen are symmetric.

Pieces may touch each other and the container. Their interiors must be
disjoint and they must lie in the closed container.

## 2. Numbers

Every number but `n` and `quarter`, which are integers, is a JSON **string**, never a
JSON number, so that nothing is rounded on the way:

    "0.128452388"   "3/7"   "-1/2"   "2 + 5*sqrt(2)/4"   "1/0.126145484"   "(3+3*sqrt(2))/2"   "1/(2*sin(pi/7))"

Grammar: integers and decimals (`12`, `0.5`, `.5`), `+ - * /`, parentheses,
`sqrt(...)`, and the two constants `sin(pi/7)` and `cos(pi/7)`, written exactly so, for the
heptagon, in ASCII characters. No exponent notation, no implicit
multiplication. Decimals are read exactly: `"0.1"` is 1/10.

In a certificate, all numbers live in one **field**, declared by the
certificate. Square roots are allowed when the result is found in that field.
Browsers compute with double-precision numbers after an irrational root, so a
number must keep its value that way, with an error of at most 10⁻⁹ units (or 10⁻⁹ of the
number, if it is larger): a difference of two huge numbers with roots is refused.

| field              | contains                                    | needed for                                    |
|--------------------|---------------------------------------------|-----------------------------------------------|
| `Q`                | rationals                                   | circles, squares, tans, dominoes, L's, T's, crosses |
| `Q(sqrt2)`         | a + b√2                                     | octagons; 45° rotations (turn = √2 − 1)       |
| `Q(sqrt3)`         | a + b√3                                     | triangles, hexagons                           |
| `Q(sqrt2,sqrt3)`   | rationals, √2, √3, √6 combined              | octagons with triangles or hexagons           |
| `Q(sin72)`         | rationals, √5, √(10 ± 2√5)                  | pentagons                                     |
| `Q(sqrt2,sin72)`   | the roots of `Q(sin72)`, √2, their products | pentagons with octagons                       |
| `Q(sqrt3,sin72)`   | the roots of `Q(sin72)`, √3, their products | pentagons with triangles or hexagons          |
| `Q(sin(pi/7))`     | rationals, sin(π/7), cos(π/7), √7           | heptagons                                     |
| `Q(sqrt2,sin(pi/7))` | the same, √2, their products              | heptagons with octagons                       |
| `Q(sqrt3,sin(pi/7))` | the same, √3, their products              | heptagons with triangles or hexagons          |
| `Q(sin72,sin(pi/7))` | the same, the roots of `Q(sin72)`, their products | heptagons with pentagons              |

A field that contains more than the shapes need is allowed.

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
  (default `"1"`), at least 0.000001. All coordinates and `side` are in that frame; the value
  proved is `side / unit`. It lets a certificate written in another frame be
  kept verbatim: MinMax Arena uses a unit container and a `radius` (§ 7).
* `side`: the size of the container (s in § 1), at most 10⁶ units. It is in the field, except
  for polygons in a circle, where it is enough that its square is: `"sqrt(65)/2"` goes with
  rational coordinates. Only products and quotients of square roots are read in this way.
  `side` and `unit` have at most 200 characters each.
* `axis`, or `base` and `foot`: for a free container only (§ 1), in the field and with at most 200 characters
  each, and 420 for `side`. `unit` is then left out, or `"1"`. For an ellipse, it is enough that the squares of `side` and `axis` are in
  the field: `"3/sqrt(2)"` goes with the coordinates of `Q(sqrt3)`.
* `placements`: exactly n placements (§ 1).
* `credit`: who wrote these coordinates, when it is not who found the packing
  (optional): `{name, date, sources, ai}`, as in § 4.
* `note`: a text (optional).

## 4. Record file

`data/records/<family>/<n>.json`:

```json
{
  "format": "packing-arena-record-1",
  "case": {"piece": "domino", "container": "square", "n": 27},
  "best": { "...": "an entry" },
  "credits": {
    "first_lean_proof": null, "best_proof": null, "lower_bound": null
  }
}
```

`best` is left out when only a lower bound is known, and no packing.

An **entry**:

| key           | meaning                                                                                           |
|---------------|---------------------------------------------------------------------------------------------------|
| `value`       | an exact value, a decimal value, or published digits: see below                                   |
| `published`   | the decimal shown by the source, when it shows one (`"3.76776+"`): the value v satisfies 3.76776 ≤ v < 3.76777; checked against `value` |
| `found`       | who found the packing: `{name, date, sources, ai}`; left out when the source names nobody             |
| `proved`      | who proved it optimal: `{name, date, sources, ai}`, with a link; left out when no proof is listed |
| `trivial`     | `true` for an obvious construction, such as rows or a piece of a regular tiling, for which nobody is credited; it says nothing about a proof; left out otherwise |
| `unnamed`     | `true` when the source gives the packing and does not say who found it; left out otherwise |
| `fills`       | `true` when no proof is needed: the pieces have exactly the area of the container, or there is only one piece, and it or the container is a circle; left out otherwise. The verifier computes it and refuses a file that says something else |
| `sources`     | list of `{name, url, id, license, accessed, note}` (name required)                                 |
| `certificate` | the coordinates, when known (§ 3). Without it the site says "coordinates missing".               |
| `note`        | free text                                                                                          |

A `value` is of one of three kinds, told apart by the way it is written:

* **exact**: an expression without a decimal point (`"6"`, `"27/8"`, `"2+5*sqrt(2)/4"`), other
  than one worth a fraction whose denominator has more than six digits, which counts as a decimal. It
  comes from the source, or from a certificate that reaches it exactly. The side of the
  certificate, if there is one, is equal to it, or larger by less than 10⁻⁶ when the
  coordinates are rounded. (The packing check itself has no tolerance.)
* **decimal**: an expression with a decimal point (`"3.304764870963"`, `"1/0.126145484"`). It is the
  side of the certificate, which must be there. The container does hold the pieces; the best
  one of this arrangement may be smaller by the last digit.
* **published digits**: a decimal ending in `+` (`"5.301+"`), when no coordinates are known. The
  true value v satisfies 5.301 ≤ v < 5.302.

`credits` are the other credits of the case, `null` when empty:

| slot                  | who gets it                                                       |
|-----------------------|-------------------------------------------------------------------|
| `first_lean_proof`    | the author of the first Lean proof                                |
| `best_proof`          | the author of the best proof, when it is not the one of `proved`  |
| `lower_bound`         | the author of the best proved lower bound; none once `best` is `proved` |

The best proof is the shortest Lean proof, in bytes, that has a certificate
([lean/README.md](lean/README.md)); until there is one, the proof that others have checked.
Comments, blank lines and the spaces that end a line do not count.
`first_lean_proof` is filled when a shorter proof replaces the first certified one.

For a proof with a certificate, the credit has `"lean": {"sha256": …, "bytes": …}`, the
hash of the file and its size without comments, and the certificate is
`data/certificates/<family>-<n>-<optimal or lower_bound>-<sha256>.json`.

A filled slot is `{"name": …, "date": …, "sources": […]}`, with the date
optional and the sources written as in an entry. `lower_bound` also has a `value`: a positive exact
expression (§ 2) of at most 200 characters, never above the best value nor above
the side of its certificate. It exceeds by more than 10⁻⁶ the side at which the container
has the area of the pieces: that bound is obvious.

A proof about one case may be one about others. If k pieces P fit in Q, and n pieces Q in C, then k·n
pieces P fit in C. So the sizes v satisfy

    v(P, C, k·n) <= v(P, Q, k) · v(Q, C, n)

and a lower bound of the left side, divided by the size of a packing for one factor, is one of the other
factor. Two halves of a square are dominoes: 14 squares give 7 dominoes, and 16 circles in a square give
8 in a domino. An octagon holds a circle: 9 circles give 9 octagons. A lower bound also holds for more pieces.

When this gives a record a greater bound, or proves it, `proved` (and the slots of the other proofs) or
`lower_bound` is a copy of the credit of the proof, without `lean`, with

* `"from": {"piece": "circle", "container": "square", "n": 16}`: the case that the proof is about;
* `"through": [{"piece": "domino", "container": "square", "n": 2}]`: the packings of the other factors, whose
  coordinates are on file (or a piece cut into squares, tans or triangles); left out when there is none.

For a free container, whose value is an area, v is the square root of the value. A circle in the best ellipse has
the value 1, a tan of leg 1 in the best triangle 1/2: a proof about any ellipse says something of circles too.

A bound with `through` is written with 12 decimals, rounded down. A credit with `from` is computed
(`tools/carry_proofs.py`), and the verifier refuses one that does not follow from the other records. Of
two proofs of the same thing, the first one published has the credit, even if its author said nothing of
this case.

The people of `found` and `proved` have a name; `date` (`YYYY`, `YYYY-MM` or
`YYYY-MM-DD`, as precise as the source) and `sources` are optional: they are where
that person's work is, when the sources of the entry do not say it. A proof, or a bound, always has a
source with a `url`: its publication, or else a page that says whose it is. An entry has at
least one of `found`, `proved`, `trivial` and `unnamed`, and only one of `found`, `trivial` and `unnamed`. `ai` is `true` when
that person says that an AI helped them, also in the slots of `credits`, and left out otherwise: the
site then writes "Ada & AI".

Names (`name` of a person or of a credit) are on one line, without hidden characters,
direction marks or more than four accents on one letter.

The `url` of a source is an `https://` link of at most 500 characters, without
spaces or `user:password@`, to a host name such as `arxiv.org` (not an address,
and no `xn--` name).

### Coordinates written once

A packing without its last pieces is also a packing of fewer pieces, and often the best one known. In the file
of such a record, `certificate` has `"first_of": 1000` instead of `placements`: they are the first n placements of
the record of 1000 pieces of the same family, whose `field`, `unit` and `side` are the same.

```json
"certificate": {"side": "54.123456789012", "first_of": 1000}
```

The file named by `first_of` has its own `placements`. `packing_verify/store.py` reads and writes these files; a
record with all its placements is valid too. A submission file always has them all.

### Packings in rows

`data/rows/<family>.json` has the obvious packings of thousands of cases that have no record: rows of
pieces, one on the other. They stand for records with `trivial`, written in short. As soon as a case has a
record, its packing leaves this file; there is no file when every case of the family has a record.

```json
{"format": "packing-arena-rows-1", "piece": "domino", "container": "circle", "packings": [
{"n": 4, "side": "sqrt(5)", "rows": [["0", "-3/2", 0, 1, 2], ["-1", "0", 1, 1, 1], ["0", "0", 1, 1, 1], ["1", "0", 1, 1, 1]]}
]}
```

`side` and `field` are those of the certificate (§ 3). Each row is `[x, y, quarter, count, step]`: `count`
pieces with the same `quarter`, the first one at (x, y) and the k-th one `k * step` further, along the
direction `along` of the packing (`["1", "0"]` when it is left out). `turn`, if there is one, is the same for
all the pieces. A packing with rows in several directions has `parts` instead: a list of `along`, `turn` and `rows`,
one for each direction. `packing_verify/rows.py` writes the record that such a packing stands for.

`python -m packing_verify data` only counts the pieces of these packings; `python -m packing_verify data/rows`
checks each one like any other certificate, which takes longer.

## 5. Deposits

### A packing (submission file)

```json
{
  "format": "packing-arena-submission-1",
  "case": {"piece": "tan", "container": "square", "n": 8},
  "certificate": { "...": "§ 3" },
  "comment": "optional",
  "tightened": true
}
```

The site first tightens the packing until its pieces touch, and looks for its exact form. This
version takes the place of the file when the verifier accepts it.

`tightened` (optional) says that this has been done before: the site then only looks whether the pieces
touch, and does the rest when they do not. Its Submit page and its tool for AI agents write it. Nothing
else rests on it: the exact check is the same.

The server runs this verifier on it. A valid packing is then compared with the
record of its case. A side larger than an exact value by at most 10⁻⁶ is the same value: rounding
explains the difference. When only the first digits `"D+"` of a value are known, or when the
coordinates on file are of somebody else than the person who found the packing, every side with
these digits is the same value: the person who found the packing may have had it, and keeps the
credit. If the two cannot be told apart, a person decides:

| outcome       | when                                                                               | effect                                       |
|---------------|------------------------------------------------------------------------------------|----------------------------------------------|
| `record`      | the side is smaller than the best value, by however little (10⁻⁹ covers the last decimals of the coordinates); when only digits D+ are known of what the finder reached, it is below D | a new best entry, credited to the depositor  |
| `coordinates` | same value, and the record has no certificate, or one whose side is larger by more than 10⁻⁹ | the certificate is added or replaced, and a value that is not exact becomes its side; who found the packing does not change |
| `known`       | same value, and a certificate on file that it does not improve                     | none: a case shows one arrangement, and the site refuses this one |
| `worse`       | none of these                                                                      | none: the site refuses it                    |

The site publishes these changes by itself (`tools/add_deposit.py`), except what a program
cannot settle, such as a side below a value that is proved optimal.

A covered case (§ 6) that has no record yet gets one from its first valid
packing (outcome `first`), or from a proof about another case that gives it a lower bound (§ 4):
then it has no `best` until its first packing, and keeps the bound. A deposit for a case that is not
covered is refused.

For each case, one packing of each depositor waits at most: a new one takes the place of
the last, unless that one is already checked.

The `credit` and `note` of a deposited certificate and the `comment` are not published.

When the depositor takes another name on the site, it replaces the old one on the packings
and the coordinates that they have published (`tools/change_name.py`). They also say there, for each
packing, whether an AI helped them (`ai`), and may change it later.

The container may have at most 10 times the area of the pieces.

### A proof (contribution file)

A Lean proof about the best value of one case, with the certificate made by `certify.yml`
([lean/README.md](lean/README.md)). The proof itself stays in its own GitHub repository.

```json
{
  "format": "packing-arena-contribution-1",
  "case": {"piece": "domino", "container": "square", "n": 27},
  "kind": "lower_bound",
  "bound": "15/2",
  "certificate": {},
  "paper": "https://arxiv.org/abs/..."
}
```

* `kind`: `optimality` (the best value cannot be improved) or `lower_bound`.
* `value`: for `optimality` only, the record value that the proof is about,
  written as in the record. The proof is refused if the record has changed since.
* `bound`: for `lower_bound` only, the value proved, with the rules of § 4. It must be greater
  by more than 10⁻⁶ than the bound on file and than the one that the areas give. It is refused
  when the best value is already proved optimal.
* Neither is accepted for what already follows from a proof about another case (`from`, § 4): a
  shorter proof is sent for that case.
* Neither is accepted when no proof is needed (`fills`, § 4).
* `certificate`: the content of the certificate, as it is; the case, the kind and the value or
  the bound must be those that it names.
* `paper`: optional, the same proof on paper, a link as in § 4. It is shown beside the Lean
  proof and is not checked.

What the proof says of other cases goes to their records at the same time.

The credit goes to the GitHub account whose repository has the proof, whoever sends it: it is
the only name that the certificate proves.

A new record replaces the old one and keeps the lower bound on file; the other credits were
about the old value and are emptied.

### Names

A packing is credited to the name of the account that sends it. A name that the records already
have, or one that looks the same (`packing_verify/names.py`), is not published before the site owner has
confirmed that it is the same person.

## 6. Families file

`data/families.json` says which cases the site covers: n from 1 to `n_max`, for
each family of `families`. A family has an `id` (its short name, as on Erich's
Packing Center, such as `taninsqu`), a `piece`, a `container`, `logo_n` (the n
whose arrangement is the family logo) and links to the source pages, if there are any. The record
of a case is `data/records/<id>/<n>.json`; a covered case may have none.

After a new family or a larger `n_max`, `python tools/fill_containers.py` writes the records of the
cases whose pieces fill the container, with their coordinates. The check of the data fails if one is missing.
Then `python tools/obvious_packings.py` gives an obvious packing to the records that have none, or a larger one,
and writes `data/rows`.

A packing of n pieces is one of n − 1 pieces as well. When a deposit is smaller than the records of the cases just
before, it takes their place without its last pieces, with the same author (`tools/add_deposit.py`).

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

1. every piece lies in the closed container;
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

Most signs of cross products are read from integer bounds of the coordinates
(2⁶⁴ times larger, rounded outwards): when the bounds of the two products do not
meet, the sign of their difference is known. The others are computed as above.

**Why the overlap test is complete.** Each piece is cut into convex parts (the
L and the T into two rectangles, the X into three, the others are convex). Two pieces have disjoint
interiors if and only if all their parts do: if the interiors met, some part of
one and some part of the other would meet on a set of positive area. For two
parts:

* Two convex polygons have disjoint interiors if and only if they can be
  separated by a line, and that line can be chosen through an edge of one of
  them (the edges of their Minkowski difference are parallel to their edges). So
  the program tries, for every edge of each polygon, whether the other polygon
  lies entirely on its outer closed side: a yes proves disjointness and a no on
  every edge proves an overlap.
* Two circles have disjoint interiors if and only if their centres are at least
  the sum of the radii apart.
* When one of them is a circle, or a half or a quarter of one, a line that separates
  them is looked for too: P is behind it and Q ahead. For a direction u, let H(u) be
  how far P goes along u, less where Q begins; such a line is one with H(u) ≤ 0. The
  directions of the sides of P and Q, and those of the ends of their arcs, cut
  the turn into intervals. Inside one, H(u) = m·u + r, where r is the sum of the radii
  of the arcs that face each other there (0 for two corners), and m goes from the corner of Q,
  or the centre of its arc, to that of P. So if H(u) ≤ 0 somewhere in the interval, this is
  also so at one of its two ends, or at the lowest point of H, the direction opposite to
  m; for two corners an interval is shorter than a half turn, and one of its ends is
  enough. The program tries all of these: the sides, the ends of the arcs, and the
  directions between the centre of an arc and each corner, or the other centre.

Lengths are compared through their squares, so no root is taken. Boxes around
the parts, with exact rational bounds, skip pairs that are far apart; strictly
separated boxes are a proof of disjointness by themselves.

**Why the container test is complete.** A polygon lies in a convex polygon, or in
a circle, if and only if its vertices do. A circle lies in a convex polygon if
and only if its centre is inside, at least the radius away from the line of each
edge; it lies in a circle of radius R if and only if the centres are at most
R − r apart, with r ≤ R. For a half or a quarter of a circle, the point that goes the
furthest is on its arc when the arc faces that way, and is one of its three corners otherwise.
A half or a quarter of a circle as the container is this circle and one or two sides. Three containers are not convex: the L is a
square without a smaller one, its notch, the X a square without one at each
corner, and the T a rectangle without two. A part that lies in the whole square or
rectangle lies in the closed container if and only if its
interior does not meet the interior of a notch, which is the overlap test above.

A triangle is a convex polygon. An ellipse is convex, so a polygon lies in it if and only if its vertices do. A circle of
centre (p, q) and radius r lies in it if and only if (x/a)² + (y/b)² ≤ 1 at all its points; with t the tangent of a quarter of
a turn at most, on each quarter of the circle, this says that a polynomial of degree 4 in t is never negative from 0 to 1.
Its signs at both ends, and the number of its roots in between with their multiplicities (Sturm's theorem), all in the
field, decide it. For a half or a quarter of a circle, only the quarters of its arc are looked at, and its corners.

**No tolerance.** Moving a piece by 10⁻⁴⁰ into another one makes the
certificate invalid (see `tests/test_verify.py` and `tests/test_shapes.py`).
