"""Do the Lean statements say what the records say? Lean answers.

Writing a statement is easy to get wrong without noticing: a parenthesis, a shape
for another, a size for a side. So nothing is checked on the text we wrote. Lean
reads the statements of every record, lean/Readback.lean prints what it
understood, and this program compares that with the data. It shares no code with
the generator, except the parser of the values.

    python tools/check_lean_statements.py write DIR     # All.lean, every statement; Only_*.lean, a shape in itself
    (lean -o All.olean All.lean; lean Readback.lean > read.txt)
    python tools/check_lean_statements.py compare read.txt

A statement file has only the definitions that its case needs (lean.definitions). All.lean has
them all, so each shape also has a file of its own, Only_*.lean, which Lean must accept.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from packing_verify import lean  # noqa: E402
from packing_verify.numbers import parse  # noqa: E402
from packing_verify.records import is_exact  # noqa: E402

BOUND = "3/2-sqrt(2)/3"     # any number will do: the statement of a lower bound, once per family
SP = "SquarePacking."
ONE = ["OfNat.ofNat", "Real", "1"]
ROUND = {"circle": "Circle", "semicircle": "Semicircle", "quarter-circle": "QuarterCircle"}  # their radius is not a Real

# Written again here, on purpose: name in the data -> what Lean must have understood.
UNDERSTOOD = {
    "circle": lambda size: [SP + "Circle", ["Real.toNNReal", size]],
    "semicircle": lambda size: [SP + "Semicircle", ["Real.toNNReal", size]],
    "quarter-circle": lambda size: [SP + "QuarterCircle", ["Real.toNNReal", size]],
    "triangle": lambda size: [SP + "RegularPolygon", ["OfNat.ofNat", "Nat", "3"], size],
    "square": lambda size: [SP + "Square", size],
    "pentagon": lambda size: [SP + "RegularPolygon", ["OfNat.ofNat", "Nat", "5"], size],
    "hexagon": lambda size: [SP + "RegularPolygon", ["OfNat.ofNat", "Nat", "6"], size],
    "heptagon": lambda size: [SP + "RegularPolygon", ["OfNat.ofNat", "Nat", "7"], size],
    "octagon": lambda size: [SP + "RegularPolygon", ["OfNat.ofNat", "Nat", "8"], size],
    "tan": lambda size: [SP + "Tan", size],
    "domino": lambda size: [SP + "Domino", size],
    "l-tromino": lambda size: [SP + "LTromino", size],
    "t-tetromino": lambda size: [SP + "TTetromino", size],
    "x-pentomino": lambda size: [SP + "XPentomino", size],
}


def records():
    for name, family in lean.families().items():
        folder = ROOT / "data" / "records" / name
        for path in sorted(folder.glob("*.json"), key=lambda p: int(p.stem)):
            record = json.loads(path.read_text(encoding="utf-8"))
            if "best" in record:
                yield family, record["case"]["n"], record["best"]["value"]


def claims():
    """Every statement to write: (family, n, kind, value)."""
    bounded = set()
    for family, n, value in records():
        yield family, n, "arrangement", value
        if is_exact(value):
            yield family, n, "optimal", value
        if family["id"] not in bounded:
            bounded.add(family["id"])
            yield family, n, "lower_bound", BOUND


def write(folder):
    folder = Path(folder)
    statements = [lean.statement(*claim) for claim in claims()]
    text = "%s\n%s\nend SquarePacking\n" % (lean.DEFINITIONS.read_text(encoding="utf-8"), "\n".join(statements))
    (folder / "All.lean").write_text(text, encoding="utf-8", newline="\n")
    alone = [family for family in lean.families().values() if family["piece"] == family["container"]]
    if {family["piece"] for family in alone} != set(lean.SHAPES):
        raise SystemExit("a shape has no family of its own")
    for family in alone:
        (folder / ("Only_%s.lean" % family["id"])).write_text(lean.challenge(family, 2, "optimal", "3"), encoding="utf-8", newline="\n")
    print("%d statements, %d shapes alone" % (len(statements), len(alone)))


def read(text):
    """A printed term as nested lists."""
    stack = [[]]
    for token in text.replace("(", " ( ").replace(")", " ) ").split():
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    (term,), = stack
    return term


def number(term):
    """The number Lean read, as a syntax tree of numbers.parse."""
    head, *args = term
    if head == "OfNat.ofNat" and args[0] == "Real":
        return "num", Fraction(int(args[1]))
    if head == "OfScientific.ofScientific" and args[0] == "Real" and args[2] == "Bool.true":
        return "num", Fraction(int(args[1]), 10 ** int(args[3][2] if isinstance(args[3], list) else args[3]))
    if head == "Real.sqrt":
        return "sqrt", number(args[0])
    if head in ("Real.sin", "Real.cos") and args == [["HDiv.hDiv", "Real", "Real", "Real", "Real.pi", ["OfNat.ofNat", "Real", "7"]]]:
        return "const", head[5:] + "(pi/7)"
    if head == "Neg.neg" and args[0] == "Real":
        return "neg", number(args[1])
    signs = {"HAdd.hAdd": "+", "HSub.hSub": "-", "HMul.hMul": "*", "HDiv.hDiv": "/"}
    if head in signs and args[:3] == ["Real"] * 3:
        return signs[head], number(args[3]), number(args[4])
    raise ValueError("not a number: %r" % (term,))


def expected_number(value):
    if not value.endswith("+"):
        return parse(value)
    digits = value[:-1]
    return "num", Fraction(digits) + Fraction(1, 10 ** len(digits.partition(".")[2]))


def problem(term, family, n, kind, value):
    """What is wrong with a statement as Lean read it, or None."""
    piece = [SP + ROUND[family["piece"]], ["OfNat.ofNat", "NNReal", "1"]] if family["piece"] in ROUND else UNDERSTOOD[family["piece"]](ONE)

    def packing(size):
        return ["Nonempty", [SP + "Packing", ["OfNat.ofNat", "Nat", str(n)], piece, UNDERSTOOD[family["container"]](size)]]

    if kind == "arrangement":
        # The size is the only free part: take it out, then compare all the rest.
        shape = term[1][3]
        size = shape[1][1] if family["container"] in ROUND else shape[-1]
        rest = packing(size)
    else:
        sizes = ["Set.ofPred", "Real", ["fun", "Real", packing("#0")]]
        if kind == "optimal":
            size, rest = term[-1], ["IsLeast", "Real", sizes, term[-1]]
        else:
            size, rest = term[-1], ["Membership.mem", "Real", ["Set", "Real"], ["lowerBounds", "Real", sizes], term[-1]]
    if term != rest:
        return "read %r, expected %r" % (term, rest)
    if number(size) != expected_number(value):
        return "read the number %r for %s" % (number(size), value)
    return None


def compare(path):
    understood = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        name, tab, term = line.partition("\t")
        if tab:
            understood[name] = read(term)
    wrong, seen = [], 0
    for family, n, kind, value in claims():
        name = "%s_%d_%s" % (family["id"], n, kind)
        term = understood.pop(name, None)
        found = "not found" if term is None else problem(term, family, n, kind, value)
        seen += 1
        if found:
            wrong.append("%s: %s" % (name, found))
    if not seen:
        wrong.append("nothing to compare")
    print("%d statements compared, %d wrong" % (seen, len(wrong)))
    for line in wrong[:20]:
        print(" ", line)
    return 1 if wrong else 0


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "write":
        write(sys.argv[2])
    elif len(sys.argv) == 3 and sys.argv[1] == "compare":
        sys.exit(compare(sys.argv[2]))
    else:
        sys.exit(__doc__)
