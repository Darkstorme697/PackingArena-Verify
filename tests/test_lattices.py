"""The obvious packings cut out of the densest regular arrangement of a piece."""

import math
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from packing_verify import lattices, obvious, tan_rows, tilings  # noqa: E402
from packing_verify.rows import certificate  # noqa: E402
from packing_verify.shapes import CONTAINERS, PIECES  # noqa: E402
from packing_verify.verify import check_certificate  # noqa: E402


def search(piece, container, n, parts=1):
    """The same as lattices.search, from fewer places."""
    found = {}
    for where, frame in lattices.jobs(piece, container):
        found.setdefault(where, []).append(lattices.explore(piece, where, n, frame, 1 % parts, parts))
    return lattices.finish(container, n, found)


class Lattices(unittest.TestCase):
    def check(self, piece, container, n, found):
        case = {"piece": piece, "container": container, "n": n}
        result = check_certificate(case, certificate(lattices.written(piece, container, n, found[n])))
        self.assertTrue(result.valid, (case, result.errors))
        self.assertAlmostEqual(result.side, found[n][0], 8, case)

    def test_all_of_them_are_packings_and_grow_with_n(self):
        for piece in PIECES:
            for container in CONTAINERS:
                if not lattices.knows(piece, container):
                    continue
                found = search(piece, container, 7, 64)
                sizes = [size for size, _how in found[1:]]
                self.assertTrue(all(a < b + 1e-12 for a, b in zip(sizes, sizes[1:])), (piece, container, sizes))
                for n in (1, 4, 7):
                    self.check(piece, container, n, found)

    def test_the_size_is_the_one_that_is_known(self):
        for piece, container, n, side in (("circle", "triangle", 10, 6 + 2 * math.sqrt(3)), ("circle", "hexagon", 7, 2 + 2 / math.sqrt(3)), ("circle", "square", 4, 4),
                                          ("circle", "circle", 7, 3), ("hexagon", "hexagon", 7, 5 / math.sqrt(3)), ("tan", "square", 8, 2), ("tan", "tan", 9, 3), ("tan", "square", 23, 5 / math.sqrt(2)),
                                          ("tan", "l-tromino", 6, 1), ("octagon", "square", 4, 2 + 2 * math.sqrt(2)), ("x-pentomino", "circle", 1, math.sqrt(5 / 2)),
                                          ("semicircle", "square", 1, 1 + 1 / math.sqrt(2)), ("semicircle", "domino", 3, 2), ("quarter-circle", "square", 16, 4), ("quarter-circle", "circle", 1, 1 / math.sqrt(2)),
                                          ("circle", "semicircle", 2, 1 + math.sqrt(2)), ("circle", "quarter-circle", 1, 1 + math.sqrt(2)), ("tan", "quarter-circle", 1, 1)):
            found = search(piece, container, n)
            self.assertAlmostEqual(found[n][0], side, 8, (piece, container, n))
            self.check(piece, container, n, found)

    def test_nothing_sticks_out_when_the_size_is_rounded_by_next_to_nothing(self):
        found = search("pentagon", "pentagon", 111)
        for n in (108, 111):
            self.check("pentagon", "pentagon", n, found)
        # A row of 42 pieces, whose step is written with as many digits as it has.
        way = lattices.Way(lattices.Frame("dense", 1, "0.33042684519803101"), 0.1545008545037203, -1.3563235556539903)
        self.check("semicircle", "tan", 873, {873: (55.48821310252892, way)})

    def test_the_least_circle_around_discs(self):
        """No place near its centre asks for less: this size is convex."""
        r = random.Random(4)
        for _ in range(500):
            discs = [(r.uniform(-3, 3), r.uniform(0, 3), r.choice((0, 0, 1))) for _ in range(r.randrange(1, 9))]
            for line in (None, 0.):
                x, y, least = lattices._least_around(discs, line)
                around = [math.pi * k / 6 for k in range(12)] if line is None else [0, math.pi]
                sizes = [max(math.hypot(a - x - far * math.cos(t), b - y - far * math.sin(t)) + s for a, b, s in discs) for t in around for far in (0, 1e-4)]
                self.assertAlmostEqual(sizes[0], least, 9)
                self.assertGreaterEqual(min(sizes), least - 1e-12)

    def test_rows_of_tans_are_packings(self):
        frame = lattices.Frame("rows", 0, None)
        rows = {part: [lattices.explore("tan", part, 60, frame)] for part in tan_rows.CONTAINERS}
        for container in ("square", "domino", "tan", "l-tromino", "t-tetromino", "x-pentomino"):
            found = lattices.finish(container, 60, {container: [[(math.inf, None)] * 61], **rows})
            for n in (1, 5, 11, 23, 40, 58):
                self.check("tan", container, n, found)
        # Squares of four tilted tans, and two rows; five straight rows and a tilted one along the long side.
        self.assertAlmostEqual(rows["square"][0][23][0], 5 / math.sqrt(2), 8)
        self.assertAlmostEqual(rows["tan"][0][58][0], 7 + 1 / math.sqrt(2), 8)

    def test_the_arrangements_are_the_densest_ones(self):
        for piece, area, density in (("circle", math.pi, math.pi / math.sqrt(12)), ("pentagon", 1.720477, 0.92131), ("hexagon", 2.598076, 1), ("heptagon", 3.633912, 0.89269),
                                     ("octagon", 4.828427, 0.90616), ("x-pentomino", 5, 1), ("semicircle", math.pi / 2, 0.935931), ("quarter-circle", math.pi / 4, 0.966883)):
            laid = lattices.Laid(piece, "square", lattices.frames(piece, "square")[0])
            (a, b), (c, d) = laid.steps
            self.assertAlmostEqual(area * len(laid.cell) / abs(a * d - b * c), density, 4, piece)

    def test_every_family_has_an_obvious_packing(self):
        self.assertEqual([(p, c) for p in PIECES for c in CONTAINERS if not obvious.knows(p, c)], [])
        self.assertFalse(any(lattices.knows(p, c) and tilings.knows(p, c) for p in PIECES for c in CONTAINERS))


if __name__ == "__main__":
    unittest.main()
