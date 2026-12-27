"""Is a name already credited in the records? Two names may look the same, on purpose or not:
a deposit under a name that the site already has waits until the site owner knows that it
is the same person (tools/add_deposit.py).

A name is compared by what it looks like: without case, accents and invisible characters,
with the letters of other alphabets that pass for Latin ones, and with its words in any order.
Too many names look the same this way rather than too few: the only cost is a question.
"""

from __future__ import annotations

import json
import re
import unicodedata
from pathlib import Path

# Before the case is dropped: a Greek "Ν" passes for N, and its small letter "ν" for v.
_LATIN = {ord(a): b for pairs in (
    "АAВBЕEЅSІIЈJКKМMНHОOРPСCТTУYХXԚQԜWҺHӀl",  # Cyrillic
    "аaвbеeѕsіiјjкkмmнhоoрpсcтtуyхxԛqԝwһhӏlԁdгrпn",
    "ΑAΒBΕEΖZΗHΙIΚKΜMΝNΟOΡPΤTΥYΧX",  # Greek
    "αaβbγyεeηnιiκkνvοoρpτtυuχxωwϲc",
    "օoոnսuɑaɩi",
) for a, b in zip(pairs[::2], pairs[1::2], strict=True)}
# "ł", "ø" or a small capital: the name of the character has the letter.
_LETTER = re.compile(r"LATIN (?:(?:SMALL|CAPITAL) LETTER|LETTER SMALL CAPITAL) (?:DOTLESS |SCRIPT )?([A-Z])(?: WITH .+)?")
# After it: "0" for "o", and "i", "1" or "|" for "l".
_ALIKE = str.maketrans("0i1|", "olll")
_AND = re.compile(r",| and | & | with | et al\b\.?")
_NAME = re.compile(r'"name": ("(?:[^"\\]|\\.)*")')


def words(name):
    """The words of a name as they look, or the whole of it when it has no letter and no digit."""
    text = "".join(c for c in unicodedata.normalize("NFKD", name.translate(_LATIN)) if unicodedata.category(c)[0] not in "MC")
    letters = (_LETTER.fullmatch(unicodedata.name(c, "")) for c in text)
    text = "".join(m[1] if m else c for c, m in zip(text, letters, strict=True)).casefold().translate(_ALIKE)
    return re.findall(r"[^\W_]+", text.replace("rn", "m").replace("vv", "w")) or ["".join(text.split())]


def names_in(text):
    """The names in a record file: of people, of teams and each of their members, of sources."""
    for name in {json.loads(quoted) for quoted in _NAME.findall(text)}:
        yield from (one.strip() for one in {name, *_AND.split(name)} if one.strip())


def credited_names(data):
    """All of them, for the site: it refuses at once a name that is taken."""
    return sorted({name for path in Path(data, "records").glob("*/*.json") for name in names_in(path.read_text(encoding="utf-8"))})


class Credited:
    """The names in the records of a data folder."""

    def __init__(self, data, instead=None):
        """instead: the texts to read in place of some of the files, by path."""
        self.whole, self.words, self.accounts = set(), set(), set()
        self.seen = set()
        for path in Path(data, "records").glob("*/*.json") if data else ():
            self.add((instead or {}).get(path) or path.read_text(encoding="utf-8"))

    def add(self, text):
        """The names of one more record file."""
        for name in {*names_in(text)} - self.seen:
            self.seen.add(name)
            parts = words(name)
            self.whole.update(("".join(parts), "".join(sorted(parts))))
            if len(parts) > 1:
                self.words.add(frozenset(parts))
        if '"lean"' in text:
            record = json.loads(text)
            credits = [record.get("best", {}).get("proved"), *(record.get("credits") or {}).values()]
            self.accounts.update(c["name"].casefold() for c in credits if c and "lean" in c)

    def has(self, name):
        """Also "Ada Lovelace (official)", when Ada Lovelace is credited."""
        parts = words(name)
        return bool(self.whole & {"".join(parts), "".join(sorted(parts))}) or any(known <= set(parts) for known in self.words)

    def has_account(self, name):
        """Is this account of GitHub credited for a certified proof? The signature of another one says that it is the same account."""
        return name.casefold() in self.accounts
