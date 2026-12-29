"""The Lean statement of a case.

A statement file is the part of lean/Definitions.lean that the case needs, word for
word, followed by one theorem whose proof is left out (sorry). Only that theorem is
written here, from the case, the kind of claim and the value; the value goes through
our own parser, so no text given by a depositor is ever copied into a Lean file.

Three kinds of claim, for a case (piece, container, n):

arrangement   n pieces fit in the container of size v
lower_bound   no container smaller than v holds n pieces
optimal       v is the least size (both claims at once)

The size of a free container is what its value says, a * b for an ellipse and the area of a triangle:
the claims are then about the values that one of them has.

A value known by its first digits only ("5.301+") has no exact number to call
optimal: its arrangement is stated for the size rounded up (5.302).

    python -m packing_verify.lean squinsqu 5 optimal
    python -m packing_verify.lean squinsqu 11 lower_bound --value 3.8
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

from . import rows
from .numbers import ParseError, enclose_expression, parse
from .records import is_exact, is_truncated

ROOT = Path(__file__).resolve().parent.parent
DEFINITIONS = ROOT / "lean" / "Definitions.lean"
NAMESPACE = "\nnamespace SquarePacking\n\n"
# A definition: its comment, then lines that are all indented but the first. Blank lines go between two of them.
DEFINITION = re.compile(r"/--(?:(?!-/).)*-/\n(?:def|structure) (\w+) [^\n]*(?:\n [^\n]*)*", re.S)
KINDS = ("arrangement", "lower_bound", "optimal")

# The size of a shape is the one of FORMAT.md: radius of a circle, of a half or a quarter of one, leg of a tan,
# short side of a domino, side of one of the squares of an L, a T or an X, side otherwise.
SHAPES = {
    "circle": "Circle (Real.toNNReal %s)",
    "semicircle": "Semicircle (Real.toNNReal %s)",
    "quarter-circle": "QuarterCircle (Real.toNNReal %s)",
    "triangle": "RegularPolygon 3 %s",
    "square": "Square %s",
    "pentagon": "RegularPolygon 5 %s",
    "hexagon": "RegularPolygon 6 %s",
    "heptagon": "RegularPolygon 7 %s",
    "octagon": "RegularPolygon 8 %s",
    "tan": "Tan %s",
    "domino": "Domino %s",
    "l-tromino": "LTromino %s",
    "t-tetromino": "TTetromino %s",
    "x-pentomino": "XPentomino %s",
}
# A free container of value v, and the claim that something fits in one.
FREE = {
    "any-ellipse": ("Ellipse a b", "∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = %s ∧ %s"),
    "any-triangle": ("Triangle base foot height", "∃ base foot height : ℝ, 0 < base ∧ 0 < height ∧ base * height / 2 = %s ∧ %s"),
}


def decimal(x):
    """The exact decimal writing of a fraction read from decimal digits."""
    digits = 0
    while (x * 10**digits).denominator != 1:
        digits += 1
        if digits > 2000:
            raise ParseError("%s has no finite decimal writing" % x)
    text = str(x * 10**digits)
    if not digits:
        return text
    text = text.rjust(digits + 1, "0")
    return text[:-digits] + "." + text[-digits:]


def write(tree):
    """A syntax tree of numbers.parse as a Lean real number, and how tightly the text
    holds together: 1 for a sum, 2 for a product, 3 for a number that needs no brackets."""
    kind = tree[0]
    if kind == "num":
        return decimal(tree[1]), 3
    if kind == "const":
        return "(Real.%s (Real.pi / 7))" % tree[1][:3], 3
    if kind == "sqrt":
        text = write(tree[1])[0]
        return "√" + (text if tree[1][0] == "num" else "(%s)" % text), 3
    if kind == "neg":
        text, strength = write(tree[1])
        return "(-%s)" % (text if strength == 3 else "(%s)" % text), 3
    level = 1 if kind in "+-" else 2
    (left, a), (right, b) = write(tree[1]), write(tree[2])
    return "%s %s %s" % (left if a >= level else "(%s)" % left, kind, right if b > level else "(%s)" % right), level


def rounded_up(value):
    """5.301+ is a number between 5.301 and 5.302: the size 5.302 is large enough."""
    digits = value[:-1]
    places = len(digits.partition(".")[2])
    return ("num", Fraction(digits) + Fraction(1, 10**places))


def statement(family, n, kind, value):
    """The theorem of one case. family: an entry of data/families.json."""
    if kind not in KINDS:
        raise ValueError("unknown kind of statement %r" % (kind,))
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise ValueError("n is a positive integer, got %r" % (n,))
    if kind == "optimal" and not is_exact(value) or kind != "arrangement" and is_truncated(value):
        raise ValueError("%s: a decimal is only close to the optimum, an exact number is needed" % value)
    if is_truncated(value):
        tree = rounded_up(value)
    else:
        tree = parse(value)
        low, _high = enclose_expression(value)      # also refuses 1/0 and sqrt(-1), which Lean calls 0
        if low <= 0:
            raise ValueError("%s: the size of a container is positive" % value)
    number, strength = write(tree)
    alone = number if strength == 3 else "(%s)" % number
    piece = SHAPES[family["piece"]].replace("(Real.toNNReal %s)", "%s") % 1

    def packing(size, alone):
        text = "Nonempty (Packing %d (%s) (%s))"
        if family["container"] in FREE:
            container, claim = FREE[family["container"]]
            return claim % (size, text % (n, piece, container))
        return text % (n, piece, SHAPES[family["container"]] % alone)

    if kind == "arrangement":
        claim = packing(number, alone)
    else:
        sizes = "{s : ℝ | %s}" % packing("s", "s")
        claim = "IsLeast\n      %s %s" % (sizes, alone) if kind == "optimal" else "%s ∈ lowerBounds\n      %s" % (alone, sizes)
    return "theorem %s_%d_%s :\n    %s := by\n  sorry\n" % (family["id"], n, kind, claim)


def theorem_name(family, n, kind):
    return "SquarePacking.%s_%d_%s" % (family["id"], n, kind)


def definitions(theorem, text=None):
    """The definitions that a theorem needs, as they are in Definitions.lean, after all that comes before the first one.

    A certificate has the hash of the statement, so a shape added for other cases must not be in it.
    A definition is needed when its name is a word of the theorem, or of a needed one, even in a
    comment: rather one too many. Would one be missing, Lean could not read the statement, and nothing
    would be certified. What is not a definition (a notation, an instance) could change the others
    without a word: it goes before the namespace, where it is in every statement.
    """
    head, namespace, body = (DEFINITIONS.read_text(encoding="utf-8") if text is None else text).partition(NAMESPACE)
    blocks = [(DEFINITION.fullmatch(block), block) for block in body.rstrip("\n").split("\n\n")]
    strange = [block for match, block in blocks if not match]
    if strange:
        raise ValueError("Definitions.lean: not a definition with its comment: %r" % strange[0][:80])
    needed, seen = set(re.findall(r"\w+", theorem)), None
    while needed != seen:
        seen = set(needed)
        for match, block in blocks:
            if match[1] in seen:
                needed.update(re.findall(r"\w+", block))
    return head + namespace + "\n\n".join(block for match, block in blocks if match[1] in needed) + "\n"


def challenge(family, n, kind, value):
    """The whole statement file."""
    theorem = statement(family, n, kind, value)
    return "%s\n%s\nend SquarePacking\n" % (definitions(theorem), theorem)


# What a file of Lean is made of, as far as its comments are concerned.
_PIECE = re.compile(r"""r(\#*)".*?"\1 | "(?:[^"\\]|\\.)*" | '(?:\\.[^']*|[^\\'])' | «[^»]*» | [^\W\d][\w'!?]* | <- | (?P<line>--[^\n]*) | (?P<block>/-) | .""",
                    re.S | re.X)
_BLOCK = re.compile("/-|-/")


def without_comments(text):
    """The file with spaces in place of its comments, so that all the rest stays at the same line and column.
    This is what Lean reads: if code were taken for a comment here, the proof would be refused."""
    out, at = [], 0
    while at < len(text):
        piece = _PIECE.match(text, at)
        end = piece.end()
        if piece["block"]:
            depth = 1
            while depth and (mark := _BLOCK.search(text, end)):
                depth += 1 if mark[0] == "/-" else -1
                end = mark.end()
            end = len(text) if depth else end
        comment = piece["line"] or piece["block"]
        out.append(re.sub(r"[^\n]", " ", text[at:end]) if comment else text[at:end])
        at = end
    return "".join(out)


def size(text):
    """The length of a proof, in bytes: without its comments, its blank lines and the spaces that end a line."""
    lines = (line.rstrip() for line in without_comments(text).split("\n"))
    return len("\n".join(line for line in lines if line).encode("utf-8"))


def families():
    doc = json.loads((ROOT / "data" / "families.json").read_text(encoding="utf-8"))
    return {f["id"]: f for f in doc["families"]}


def best_on_file(family_id, n):
    """The packing of a case in data/, or {}."""
    family = families()[family_id]
    record = rows.on_file(ROOT / "data", {"piece": family["piece"], "container": family["container"], "n": n})
    return (record or {}).get("best", {})


def record_value(family_id, n):
    """The value of a record of data/, or None."""
    return best_on_file(family_id, n).get("value")


def main(argv=None):
    parser = argparse.ArgumentParser(prog="packing_verify.lean", description="Write the Lean statement of a case.")
    parser.add_argument("family", help="for example squinsqu")
    parser.add_argument("n", type=int)
    parser.add_argument("kind", choices=KINDS)
    parser.add_argument("--value", help="a number such as 2+sqrt(2)/2; by default, the value of the record")
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    known = families()
    if args.family not in known:
        parser.error("unknown family %s" % args.family)
    best = best_on_file(args.family, args.n)
    if "fills" in best and args.kind != "arrangement":
        parser.error("no proof is needed: the pieces fill the container")
    value = args.value or best.get("value")
    if value is None:
        parser.error("no record for this case: give --value")
    try:
        text = challenge(known[args.family], args.n, args.kind, value)
    except (ValueError, ArithmeticError) as error:
        parser.error(str(error))
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
