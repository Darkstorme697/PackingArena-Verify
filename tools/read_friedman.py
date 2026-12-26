"""Reads pages of Erich's Packing Center into a table of facts.

    python tools/read_friedman.py FOLDER > sources/friedman/YYYY-MM-DD.tsv

FOLDER holds the pages, one file per family, named after it (squintri.html). Only
facts are taken: the value, who found or proved it, and when. A line per case, or
per run of cases that share everything:

    family  n (or a-b)  value  published decimal  found by  date  proved by  date  note

The value is the exact expression of the page when it agrees with the decimal that
the page shows, and that decimal otherwise. A trivial case has no name. What could
not be read goes to stderr.
"""

import html
import pathlib
import re
import sys
import unicodedata

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))

from packing_verify.numbers import ParseError, parse, parse_published  # noqa: E402
from packing_verify.records import check_published, value_interval  # noqa: E402

MONTHS = "January February March April May June July August September October November December".split()

# These two pages give the long side of the L; the value is the side of its cells.
HALVED = ("cirinl", "squinl")

# Slips of the pages.
NAMES = {"Aapo Lippoen": "Aapo Lipponen", "JBeppe Björkland": "Beppe Björkland", "Jonathan Viqueratl": "Jonathan Viquerat",
         "Melissen": "Hans Melissen", "Yanis Homes": "Yanis Gomes"}


def cells(page):
    """The text of each table cell, one line per <br>."""
    for cell in re.split(r"<td[^>]*>", page, flags=re.I)[1:]:
        cell = re.sub(r"<br\s*/?>", "\n", re.sub(r"\s+", " ", cell), flags=re.I)
        text = html.unescape(re.sub(r"<[^>]+>", "", cell)).replace("\xa0", " ")
        yield unicodedata.normalize("NFC", "\n".join(line.strip() for line in text.split("\n") if line.strip()))


def cases(page):
    """n -> the text about it. Numbers and values come in the same cell, or a row of
    numbers comes before the row of values."""
    out, waiting = {}, []
    for cell in cells(page):
        label = re.match(r"(\d+)(?:\.?\s*[-–]\s*(\d+))?\s*(?:\.(?!\d)|$)\s*", cell)
        if label:
            waiting.append((int(label[1]), int(label[2] or label[1])))
            cell = cell[label.end():]
        cell = re.sub(r"^([rs]) (?=\d)", r"\1 = ", cell)  # a missing "="
        if waiting and re.search(r"^[a-z]\s*=", cell, re.M):
            first, last = waiting.pop(0)
            for n in range(first, last + 1):
                out.setdefault(n, cell)
    return out


def expression(text):
    """'2(6+2√2)/5' -> '2*(6+2*sqrt(2))/5'"""
    text = text.translate(str.maketrans("–−[]", "--()"))
    out = []
    tokens = iter(re.findall(r"\d*\.\d+|\d+|\S", text))
    for token in tokens:
        if out and re.match(r"[\d.(√]", token) and re.search(r"[\d)]$", out[-1]):
            out.append("*")
        if token == "√":
            token = next(tokens, "")
            out.append("sqrt" + ("(" if token == "(" else "(%s)" % token))
        else:
            out.append(token)
    return "".join(out)


def value(lines):
    """The value and the decimal shown, None for the one that is not there."""
    exact = shown = None
    for piece in "=".join(re.sub(r"^[a-z]\s*=", "", line) for line in lines).split("="):
        piece = piece.strip().rstrip("*")
        if re.fullmatch(r"\d*\.\d+\s*\+*", piece):
            shown = re.sub(r"^\.", "0.", piece.rstrip("+ ")) + "+"
        else:
            try:
                parse(expression(piece))
                exact = exact or expression(piece)
            except ParseError:
                pass
    if exact and shown and check_published(exact, shown) is not True:
        # The page may round its decimal up: 10.07107+ for 3+5*sqrt(2) = 10.07106...
        low, high = parse_published(shown)
        x = value_interval(exact)[0]
        if not 2 * low - high <= x <= high:
            return shown, None, "expression not used: %s" % exact
        shown = None
    if exact and exact.isdigit():
        shown = exact
    return exact or shown, shown if exact else None, None if exact or shown else "no value"


def credit(verb, text):
    """(name, date) after 'Found by' or 'Proved by', or None."""
    m = re.search(verb + r"(?: to this accuracy)? by (.+?)(?:,? in (?:early |late )?(?:(%s) )?(\d{4}))?\s*(?:(?<! [A-Z])\.(?= |$)|(?=\s(?:and )?Proved)|$)" % "|".join(MONTHS), text)
    if not m:
        return None
    name = re.sub(r"\bet al$", "et al.", re.sub(r"^the ", "", m[1])).removesuffix(" and")
    date = m[3] and (m[3] + ("-%02d" % (MONTHS.index(m[2]) + 1) if m[2] else ""))
    return NAMES.get(name, name), date or ""


def fact(family, text):
    """The columns after n, and a remark or None."""
    lines = text.split("\n")
    k = [i for i, line in enumerate(lines) if re.match(r"[a-z]\s*=", line)]
    v, shown, remark = value([line for line in lines[:k[-1] + 1] if "√" in line or re.match(r"[a-z]\s*=", line)])
    rest = " ".join(lines[k[-1] + 1:])
    found, proved = credit("Found", rest), credit("Proved", rest)
    if found and proved and not found[1]:
        found = (found[0], proved[1])
    if not found and not proved and "rivial" not in rest:
        remark = "no credit: %r" % rest
    note = " ".join(re.findall(r"Improved .*?\d{4}\.", rest))
    if "to this accuracy" in rest:
        note = "Proved optimal to the accuracy shown."
    if family in HALVED and v:
        note = "The page gives the long side of the L: %s." % (shown or v)
        v = half_shown(v) if v.endswith("+") else half(v)
        shown = v if v.isdigit() else None
    return [v or "", shown or "", *(found or ("", "")), *(proved or ("", "")), note], remark


def half(exact):
    if exact.isdigit():
        return exact + "/2" if int(exact) % 2 else str(int(exact) // 2)
    top = re.sub(r"\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)", "", exact)  # what stands outside the parentheses
    if "+" in top or "-" in top:
        return "(%s)/2" % exact
    over = re.fullmatch(r"(.*)/(\d+)", exact)
    return "%s/%d" % (over[1], 2 * int(over[2])) if over else exact + "/2"


def half_shown(shown):
    """The digits of half a number known as D+, as many as are sure."""
    low, high = (x / 2 for x in parse_published(shown))
    digits = len(shown.partition(".")[2]) - 1
    if int(low * 10 ** digits) != -int(-high * 10 ** digits // 1) - 1:
        digits -= 1
    whole = int(low * 10 ** digits)
    return "%d.%0*d+" % (whole // 10 ** digits, digits, whole % 10 ** digits)


def rows(family, page):
    """The lines of a family, runs of equal cases together."""
    runs = []
    for n, text in sorted(cases(page).items()):
        columns, remark = fact(family, text)
        if remark:
            print("%s %d: %s" % (family, n, remark), file=sys.stderr)
        if runs and runs[-1][1] == n - 1 and runs[-1][2] == columns:
            runs[-1][1] = n
        else:
            runs.append([n, n, columns])
    for first, last, columns in runs:
        yield "\t".join([family, str(first) if first == last else "%d-%d" % (first, last)] + columns).rstrip()


def main():
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    print("# Values shown on Erich's Packing Center (https://erich-friedman.github.io/packing/).")
    print("# Facts only (value, credit, date); no picture or text of the pages is reproduced.")
    print("# family\tn (or a-b)\tvalue (exact expression, or published decimal ending in +)\tpublished decimal\tfound by\tdate\tproved by\tdate\tnote")
    for path in sorted(pathlib.Path(sys.argv[1]).glob("*.html")):
        for row in rows(path.stem, path.read_text(encoding="utf-8", errors="replace")):
            print(row)


if __name__ == "__main__":
    main()
