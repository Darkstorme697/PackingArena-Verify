"""Rows of tans along the sides of a rectangle or of a tan, one after the other: straight ones, as high as a short side,
and tilted ones, with the long sides of the pieces along the row. lattices.py searches them with the other obvious
packings of tans.

What a row leaves free is a smaller rectangle, or a smaller tan. Only the lengths that rows add up to count: whole
numbers of short sides and of halves of a long one.
"""

from __future__ import annotations

import math
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache

EPS = 1e-9
HALF = math.sqrt(2) / 2  # of a long side
WIDE = {"square": 1, "domino": 2, "bar": 3}  # rectangles, 1 high
CONTAINERS = (*WIDE, "tan")
# What a row takes: (short sides, halves of a long side). In a rectangle the last one is a row of squares of four tans.
ROWS = ((1, 0), (0, 1), (0, 2))


def _in_rectangle(length):
    """How many tans each row holds in a rectangle that is this long."""
    halves = int(length / HALF + EPS)
    return 2 * int(length + EPS), max(halves - 1, 0), 4 * (halves // 2)


def _in_tan(side):
    """The same for a tan: the first two rows lie along a short side, the last one along the long side."""
    halves = int(side / HALF + EPS)
    return max(2 * int(side + EPS) - 1, 0), max(halves - 1, 0), max(2 * halves - 2, 0)


class _Lengths:
    """The lengths that rows add up to, and which one is left under a row."""

    def __init__(self, top, holds):
        self.all = sorted((i + j * HALF, i, j) for i in range(int(top) + 1) for j in range(int((top - i) / HALF) + 1))
        self.reals = [x for x, _i, _j in self.all]
        self.holds = [holds(x) for x in self.reals]
        self.under = [[self.find(x - i - j * HALF) for i, j in ROWS] for x in self.reals]

    def find(self, x):
        return bisect_right(self.reals, x + EPS) - 1  # -1: there is no room


@cache
def _table(container, bits):
    """(lengths, heights, [[(number of tans, does the row stand, which row)] by height] by length), for fewer than 2 ** bits tans."""
    wide = WIDE.get(container, F(1, 2))
    top = math.sqrt(2 ** bits / 2 / wide) + 2
    if container == "tan":
        lengths, best = _Lengths(top, _in_tan), []
        for holds, under in zip(lengths.holds, lengths.under):
            best.append(max(((best[u][0] + m, False, k) for k, (m, u) in enumerate(zip(holds, under)) if u >= 0 and m), default=(0, False, None), key=lambda b: b[0]))
        return lengths, None, best
    lengths, heights, best = _Lengths(wide * top, _in_rectangle), _Lengths(top, _in_rectangle), []
    for across, narrower in zip(lengths.holds, lengths.under):
        row = []
        for up, lower in zip(heights.holds, heights.under):
            found = (0, False, None)
            for k in range(3):
                if across[k] and lower[k] >= 0 and across[k] + row[lower[k]][0] > found[0]:
                    found = across[k] + row[lower[k]][0], False, k
                if up[k] and narrower[k] >= 0 and up[k] + best[narrower[k]][len(row)][0] > found[0]:
                    found = up[k] + best[narrower[k]][len(row)][0], True, k
            row.append(found)
        best.append(row)
    return lengths, heights, best


def _best(container, bits, size):
    lengths, heights, best = _table(container, bits)
    return best[lengths.find(size)] if container == "tan" else best[lengths.find(size * WIDE[container])][heights.find(size)]


def search(container, n_max):
    """[(size, (short sides, halves of a long side, of how many sizes they are))], with n as the index."""
    bits = n_max.bit_length()
    lengths, heights, _all = _table(container, bits)
    sizes = {x: (i, j, 1) for x, i, j in (heights or lengths).all}
    if heights:
        for x, i, j in lengths.all:
            if x / WIDE[container] <= heights.reals[-1]:
                sizes.setdefault(x / WIDE[container], (i, j, WIDE[container]))
    out = [(0., None)]
    for size, how in sorted(sizes.items()):
        while len(out) <= min(_best(container, bits, size)[0], n_max):
            out.append((size, how))
    return out


def written(container, n, how, numbers):
    """(size, {(tilted, standing): [(x, y, quarter, count)]}) of n tans, with exact numbers. A tilted piece is turned by 45 degrees more."""
    i, j, of = how
    half, one = numbers.sqrt(2) / 2, numbers(1)
    size = (i * one + j * half) / of
    lengths, heights, best = _table(container, n.bit_length())
    x, y, parts, left = numbers(0), numbers(0), {}, n

    def put(tilted, stands, lines):
        nonlocal left
        for u, v, quarter, count in lines:
            count = min(count, left)
            left -= count
            if count > 0:
                parts.setdefault((tilted, stands), []).append((u, v, quarter, count))

    if container == "tan":
        side = size
        while left:
            _n, _stands, k = best[lengths.find(float(side))]
            m, whole = int(float(side) / HALF + EPS), int(float(side) + EPS)
            if k == 0:
                put(False, False, [(one / 2, y + one / 2, 0, whole), (one / 2, y + one / 2, 2, whole - 1)])
            elif k == 1:  # from the long side of the container
                first, second = m // 2, (m - 1) // 2
                put(True, False, [(side - half * (2 * first - 1), y, 2, first), (side - 2 * half * second, y + half, 0, second)])
            else:
                put(True, None, [(side - half * (1 + a), y + half * a, quarter, count) for a, quarter, count in ((0, 2, m - 1), (1, 0, m - 2), (m - 1, 1, 1))])
            side = side - (ROWS[k][0] * one + ROWS[k][1] * half)
            y = y if k == 2 else y + ROWS[k][0] * one + ROWS[k][1] * half
        return size, parts

    wide, high = size * WIDE[container], size
    while left:
        _n, stands, k = best[lengths.find(float(wide))][heights.find(float(high))]
        length = float(high if stands else wide)
        m, whole = int(length / HALF + EPS), int(length + EPS)
        if k == 0:
            put(False, stands, [(x + one / 2, y + one / 2, quarter, whole) for quarter in (0, 2)])
        elif k == 1:  # (along the row, across it, quarter, count)
            lines = [(half, 0 * one, 1 if stands else 2, m // 2), (2 * half, half, 3 if stands else 0, (m - 1) // 2)]
            put(True, stands, [(x + v, y + u, *rest) if stands else (x + u, y + v, *rest) for u, v, *rest in lines])
        else:
            put(True, stands, [(x + u, y + v, quarter, m // 2) for u, v, quarter in ((half, 0 * one, 2), (half, 2 * half, 0), (0 * one, half, 1), (2 * half, half, 3))])
        takes = ROWS[k][0] * one + ROWS[k][1] * half
        if stands:
            x, wide = x + takes, wide - takes
        else:
            y, high = y + takes, high - takes
    return size, parts


def step(tilted, stands, numbers):
    """From a piece of a row to the next one: None stands for the long side of a tan."""
    one, zero, long = numbers(1), numbers(0), numbers.sqrt(2)
    if stands is None:
        return -long / 2, long / 2
    along = long if tilted else one
    return (zero, along) if stands else (along, zero)
