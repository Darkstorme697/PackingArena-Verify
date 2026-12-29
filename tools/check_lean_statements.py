"""Do the Lean statements say what the records say? Lean answers.

Writing a statement is easy to get wrong without noticing: a parenthesis, a shape
for another, a size for a side. So nothing is checked on the text we wrote. Lean
reads the statements, lean/Readback.lean prints what it understood, and this
program compares that with the data. It shares no code with the generator, except
the parser of the values.

From one record to the next of a family, only the digits of n and of the value change.
So Lean reads the first record and the last one of every family and, for every container,
the longest value of every form: "5+3*sqrt(2)" and "7+12*sqrt(3)" have the same one.

    python tools/check_lean_statements.py write DIR     # All.lean, every statement; Only_*.lean, a shape in itself
    (lean -o All.olean All.lean; lean Readback.lean > read.txt)
    python tools/check_lean_statements.py compare read.txt

A statement file has only the definitions that its case needs (lean.definitions). All.lean has
them all, so each shape also has a file of its own, Only_*.lean, which Lean must accept.
"""

import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from packing_verify import free, lean  # noqa: E402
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

ZERO = ["OfNat.ofNat", "Real", "0"]


def times(a, b):
    return ["HMul.hMul", "Real", "Real", "Real", a, b]


# A free container: how many lengths it has, those that are positive, its shape and what it is worth. Inside of as many
# "exists", the first of them is the last number of Lean.
FREE = {
    "any-ellipse": (2, (0, 1), "Ellipse", times),
    "any-triangle": (3, (0, 2), "Triangle", lambda base, _foot, height: ["HDiv.hDiv", "Real", "Real", "Real", times(base, height), ["OfNat.ofNat", "Real", "2"]]),
}


def fits(packing, container, size):
    """The claim that a packing (of a shape as Lean has it) is in a container of this size, or in a free one worth it."""
    if container not in FREE:
        return packing(UNDERSTOOD[container](size))
    count, positive, name, value = FREE[container]
    lengths = ["#%d" % (count - 1 - k) for k in range(count)]
    claim = ["And", ["Eq", "Real", value(*lengths), size], packing([SP + name, *lengths])]
    for k in reversed(positive):
        claim = ["And", ["LT.lt", "Real", ZERO, lengths[k]], claim]
    for _length in lengths:
        claim = ["Exists", "Real", ["fun", "Real", claim]]
    return claim


def records():
    """(family, n, value) of every record, then of what it gives in a free container."""
    families = lean.families()
    heirs = {(f["piece"], held): f for f in families.values() for held in free.HOLDS.get(f["container"], ())}
    for name, family in families.items():
        heir = heirs.get((family["piece"], family["container"]))
        folder = ROOT / "data" / "records" / name
        for path in sorted(folder.glob("*.json"), key=lambda p: int(p.stem)):
            record = json.loads(path.read_text(encoding="utf-8"))
            if "best" in record:
                yield family, record["case"]["n"], record["best"]["value"]
                if heir:
                    yield heir, record["case"]["n"], free.entry(record["best"], record["case"])["value"]


def claims():
    """The statements to write: (family, n, kind, value)."""
    first, last, longest = {}, {}, {}
    for record in records():
        family, _n, value = record
        first.setdefault(family["id"], record)
        last[family["id"]] = record
        form = family["container"], re.sub(r"\d+", "0", value)
        if form not in longest or len(value) > len(longest[form][2]):
            longest[form] = record
    for family, n, value in {(family["id"], n): (family, n, value) for family, n, value in (*first.values(), *last.values(), *longest.values())}.values():
        yield family, n, "arrangement", value
        if is_exact(value):
            yield family, n, "optimal", value
    for family, n, _value in first.values():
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
    for name in lean.FREE:
        family = next(f for f in lean.families().values() if f["container"] == name)
        (folder / ("Only_%s.lean" % family["id"])).write_text(lean.challenge(family, 2, "optimal", "3"), encoding="utf-8", newline="\n")
    print("%d statements, %d shapes alone" % (len(statements), len(alone) + len(lean.FREE)))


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

    def packing(shape):
        return ["Nonempty", [SP + "Packing", ["OfNat.ofNat", "Nat", str(n)], piece, shape]]

    container = family["container"]
    if kind == "arrangement":
        # The size is the only free part: take it out, then compare all the rest.
        if container in FREE:
            count, positive, _name, _value = FREE[container]
            inside = term
            for _length in range(count):
                inside = inside[-1][-1]
            for _positive in positive:
                inside = inside[-1]
            size = inside[1][-1]
        else:
            shape = term[1][3]
            size = shape[1][1] if container in ROUND else shape[-1]
        rest = fits(packing, container, size)
    else:
        sizes = ["Set.ofPred", "Real", ["fun", "Real", fits(packing, container, "#%d" % FREE[container][0] if container in FREE else "#0")]]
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
