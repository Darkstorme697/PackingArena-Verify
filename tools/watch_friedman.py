"""Compares Erich's Packing Center with the records, and lists what a person should look at.

    python tools/watch_friedman.py [--pages FOLDER] [--issue FOLDER [--previous FILE]]

The pages come from the links of data/families.json, one request at a time, or from
FOLDER (one file per family, squintri.html). One line per difference:

    a better value on a page, beyond the rounding of its digits
    a case that has no record
    a proof for a record that has none
    the same value, found by somebody else
    a case of a page that could not be read

No record is changed. Values of ours that are better, the slips in NAMES, dates that
are more precise and the differences in SETTLED are left out. The exit status is 1,
and nothing is written, when a page cannot be read any more.

--issue writes body.md, lines.txt and, if some lines are not in the FILE of the
previous body, comment.md: the texts of the issue that watch.yml keeps.

The text of a page is data, not to be trusted: every line goes through plain().
"""

import argparse
import json
import pathlib
import re
import sys
import time
import unicodedata
import urllib.request
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]

import read_friedman  # noqa: E402
from packing_verify.numbers import parse_published  # noqa: E402
from packing_verify.records import value_interval  # noqa: E402

SAME = Fraction(1, 10**6)  # two sides that differ by less are the same value (FORMAT.md)
AGENT = "Mozilla/5.0 (compatible; records-watch)"
PAUSE = 2  # seconds between two pages
MAX_PAGE = 5 * 10**6  # bytes
MAX_LINES, MAX_LINE = 300, 200  # an issue holds 65,536 characters
FENCE = "```"

# Looked at: the same value was published before, there or elsewhere, by the person credited here.
# Another value or another name on the page comes out again.
SETTLED = {
    ("cirinhex", 22): ("5.95174+", "Beppe Björkland"),  # Packomania, 2020
    ("cirintan", 16): ("11.89198+", "Joshua Wolk"),  # the same page, 2006, and Packomania
    ("linoct", 3): ("10*(3-2*sqrt(2))", "Aapo Lipponen"),
    ("linoct", 4): ("3*(2-sqrt(2))", "Aapo Lipponen"),
    ("linsqu", 28): ("8+5*sqrt(2)/4", "Yanis Gomes"),  # MinMax Arena, one day before
    ("octinsqu", 21): ("11.47891+", "Yanis Gomes"),  # the name was lost when the page was put right
    ("octinsqu", 22): ("11.63403+", "Joshua Wolk"),  # the same
    ("octintri", 14): ("14.23921+", "Aristotle Papowitz"),  # the same
    ("octintri", 17): ("16.06191+", "Bhavithran Ananthan"),  # the same
    ("peninsqu", 26): ("7.57344+", "Beppe Björkland"),  # MinMax Arena
    ("dominoct", 29): ("3.73082+", "Jonathan Gunawan"),  # Packing Arena, 24 December 2026; there on the 27th
    ("dominoct", 39): ("4.25847+", "Jonathan Gunawan"),  # the same
    ("linpen", 26): ("7.27260+", "Jonathan Gunawan"),  # the same
    ("lintri", 12): ("10.21346+", "Joshua Wolk"),  # smaller here
    ("octintan", 47): ("23.93768+", "Jonathan Gunawan"),  # the packing of September, tightened here on 26 December
    ("tanindom", 29): ("2.74705+", "Jonathan Gunawan"),  # Packing Arena, 24 December 2026; there on the 27th
    ("taninsqu", 14): ("2.76245+", "Yanis Gomes"),  # MinMax Arena, 12 December 2026
    ("taninsqu", 24): ("(2+11*sqrt(2))/5", "Yanis Gomes"),  # the same
    ("taninsqu", 31): ("3.97549+", "Jonathan Gunawan"),  # Packing Arena, 22 December 2026; there on the 27th
    ("tanintan", 37): ("6.12066+", "Yanis Gomes"),  # smaller here
    ("tanintri", 28): ("5.94096+", "Jonathan Gunawan"),  # Packing Arena, 24 December 2026; there on the 27th
    ("triinpen", 13): ("2.017+", "Timo Berthold et al."),  # 2.01780 in their data
    ("linhex", 33): ("6.65006+", "Jaeseok Park"),  # here one day before
    ("linsqu", 35): ("8+2*sqrt(2)", "Jaeseok Park"),  # MinMax Arena, 12 days before
    ("peninl", 48): ("5.88968+", "Jaeseok Park"),  # here since 22 December
    ("squintan", 49): ("10.60660+", "Joshua Wolk"),  # plain rows, 15/sqrt(2)
    ("taninoct", 18): ("1.414211+", "Jaeseok Park"),  # here since 24 December
    ("taninpen", 26): ("2.88906+", "Jaeseok Park"),  # here since 22 December
    ("taninsqu", 23): ("3.45794+", "Yanis Gomes"),  # published on 17 November by Joost de Winter
    ("tanintri", 19): ("4.94035+", "Jaeseok Park"),  # here since 22 December
}


class Unreadable(Exception):
    """A page that does not read any more. The message holds no text of the page."""


def plain(text):
    """One line that is safe in a code block and in a log: no control or invisible
    character, no backtick, no mention, no workflow command."""
    text = "".join(" " if c.isspace() else c for c in text if c.isspace() or unicodedata.category(c)[0] != "C")
    text = text.replace("`", "'").replace("@", "(at)").replace("##[", "# [")
    text = re.sub(r":(?=:)", ": ", text)
    text = re.sub(r" +", " ", text).strip()
    return text if len(text) <= MAX_LINE else text[:MAX_LINE - 3] + "..."


def bounds(value):
    """[low, high) for the digits D+; an exact value stands for all those of FORMAT.md § 5."""
    if value.endswith("+"):
        return parse_published(value)
    low = value_interval(value)[0]
    return low, low + SAME


def words(name):
    plain_letters = "".join(c for c in unicodedata.normalize("NFKD", name) if not unicodedata.combining(c))
    return set(re.findall(r"\w+", plain_letters.lower()))


def same_person(a, b):
    """'Melissen' and 'Hans Melissen' are."""
    a, b = words(a), words(b)
    return bool(a and b) and (a <= b or b <= a)


def who(person):
    return "%s (%s)" % (person["name"], person["date"]) if person.get("date") else person.get("name", "nobody")


def compare(family, n, columns, record):
    """The differences for one case that was read."""
    value, shown, finder, found_date, prover, proof_date, _ = columns
    found, proved = {"name": finder, "date": found_date}, {"name": prover, "date": proof_date}
    text = shown if shown and shown != value else ""
    text = "%s = %s" % (value, text) if text else value
    where = "%s %d: " % (family, n)
    if not record or "best" not in record:
        return [where + "no record; the page has %s%s%s" % (
            text, ", found by " + who(found) if finder else "", ", proved by " + who(proved) if prover else "")]
    if SETTLED.get((family, n)) == (value, finder):
        return []
    best = record["best"]
    ours = best["value"]
    owner = best.get("found", {})
    low, high = bounds(value)
    v = bounds(ours)[0]
    if v >= high:
        # Our packing may miss digits that we already know: they are in the note.
        if (shown or value) in re.findall(r"[\d.]+\+", best.get("note", "")):
            return []
        if v < 2 * high - low and (not finder or same_person(finder, owner.get("name", ""))):
            return []
        return [where + "better value %s, found by %s%s; ours is %s, found by %s" % (
            text, who(found) if finder else "nobody", ", proved by " + who(proved) if prover else "", ours, who(owner))]
    if v < low - max(SAME, high - low):
        return [where + "proved optimal at %s by %s, but ours is %s" % (text, who(proved), ours)] if prover else []
    out = []
    # A finder with a link to their own work was looked at as well.
    if v >= low - SAME and finder and not same_person(finder, owner.get("name", "")) and not owner.get("sources"):
        out.append(where + "same value %s, found by %s there and by %s here" % (text, who(found), who(owner)))
    if prover and "proved" not in best and not best.get("fills"):
        out.append(where + "proof by %s for %s" % (who(proved), text))
    return out


def differences(family, link, page, records):
    """The lines of one page; records: n -> the record file."""
    out, read = [], set()
    for n, text in sorted(read_friedman.cases(page).items()):
        try:
            columns, remark = read_friedman.fact(family, text)
            lines = compare(family, n, columns, records.get(n)) if columns[0] else None
        except (ArithmeticError, IndexError, ValueError):
            lines = None
        if lines is None:
            continue
        read.add(n)
        out += lines
        if remark and remark.startswith("no credit"):
            out.append("%s %d: the credit on the page could not be read" % (family, n))
    cited = {n for n, record in records.items() if any(s.get("url") == link for s in record.get("best", {}).get("sources", []))}
    lost = sorted(cited - read)
    if not read or 4 * len(lost) > len(cited):
        raise Unreadable("%d cases read, %d of the %d records that cite the page are missing" % (len(read), len(lost), len(cited)))
    return out + ["%s %d: the case on the page could not be read" % (family, n) for n in lost]


def download(url):
    for wait in (10, 30, None):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": AGENT}), timeout=30) as answer:
                page = answer.read(MAX_PAGE + 1)
            if len(page) > MAX_PAGE:
                raise Unreadable("more than %d bytes" % MAX_PAGE)
            return page
        except OSError as error:
            if wait is None:
                raise Unreadable("%s %s" % (type(error).__name__, getattr(error, "code", type(getattr(error, "reason", "")).__name__))) from None
            time.sleep(wait)


def watch(data, pages=None):
    """(lines, families that could not be read)"""
    lines, failed = [], []
    families = json.loads((data / "families.json").read_text(encoding="utf-8"))["families"]
    first = True
    for family in families:
        link = family["links"].get("friedman")
        if not link:
            continue
        name = family["id"]
        try:
            if pages:
                path = pages / (name + ".html")
                if not path.is_file():
                    raise Unreadable("no file")
                page = path.read_bytes()
            else:
                if not first:
                    time.sleep(PAUSE)
                first = False
                page = download(link)
            records = {int(p.stem): json.loads(p.read_text(encoding="utf-8")) for p in (data / "records" / name).glob("*.json")}
            lines += differences(name, link, page.decode("utf-8", "replace"), records)
        except Unreadable as error:
            failed.append("%s: %s" % (name, error))
    return [plain(line) for line in lines], failed


def block(lines):
    return "%stext\n%s\n%s\n" % (FENCE, "\n".join(lines), FENCE)


def listed(body):
    """The lines of the code block of a body."""
    parts = body.replace("\r\n", "\n").split(FENCE)
    return parts[1].split("\n")[1:-1] if len(parts) >= 3 else []


def issue_texts(lines, previous=""):
    """(body, comment or None): the comment has the lines that the previous body has not."""
    shown = lines[:MAX_LINES]
    if not shown:
        return "No difference between Erich's Packing Center and the records.\n", None
    body = "Differences between Erich's Packing Center and the records. No record was changed.\n\n" + block(shown)
    if len(lines) > len(shown):
        body += "\n%d more lines are in the log of the run.\n" % (len(lines) - len(shown))
    old = set(listed(previous))
    new = [line for line in shown if line not in old]
    return body, "New:\n\n" + block(new) if new else None


def main(argv=None):
    parser = argparse.ArgumentParser(description="Compare Erich's Packing Center with the records.")
    parser.add_argument("--data", type=pathlib.Path, default=ROOT / "data")
    parser.add_argument("--pages", type=pathlib.Path, help="read the pages from this folder")
    parser.add_argument("--issue", type=pathlib.Path, help="write the texts of the issue in this folder")
    parser.add_argument("--previous", type=pathlib.Path, help="the body that the issue has now")
    args = parser.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    lines, failed = watch(args.data, args.pages)
    for line in lines:
        print(line)
    if failed:
        for line in failed:
            print("not read: " + plain(line), file=sys.stderr)
        return 1
    if args.issue:
        previous = args.previous.read_text(encoding="utf-8") if args.previous else ""
        body, comment = issue_texts(lines, previous)
        args.issue.mkdir(parents=True, exist_ok=True)
        for name, text in (("body.md", body), ("comment.md", comment), ("lines.txt", "".join(line + "\n" for line in lines))):
            if text is None:
                (args.issue / name).unlink(missing_ok=True)
            else:
                (args.issue / name).write_text(text, encoding="utf-8", newline="\n")
    print("%d differences" % len(lines), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
