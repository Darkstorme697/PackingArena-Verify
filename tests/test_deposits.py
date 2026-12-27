import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from fractions import Fraction

from certified import bundle_of, claim_of
from packing_verify.deposits import check_contribution, outcome, useless_from
from packing_verify.files import check_file
from packing_verify.records import certificate_side, check_record, check_submission, link_host, side_against, value_interval

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASE = {"piece": "domino", "container": "square", "n": 1}


def certificate(side, unit="1", field="Q"):
    """One domino at the bottom left: valid for every side of at least 2."""
    return {"field": field, "unit": unit, "side": side, "placements": [{"x": unit, "y": "(%s)/2" % unit}]}


def record(value, cert=None, published=None, **credits):
    slots = ("first_lean_proof", "best_proof", "lower_bound")
    best = {"value": value, "found": {"name": "Bob", "date": "2020"}, "sources": [{"name": "Somewhere"}]}
    if published:
        best["published"] = published
    if cert:
        best["certificate"] = cert
    return {"format": "packing-arena-record-1", "case": dict(CASE), "best": best,
            "credits": dict(dict.fromkeys(slots), **credits)}


def submission(*args, **kwargs):
    return {"format": "packing-arena-submission-1", "case": dict(CASE), "certificate": certificate(*args, **kwargs)}


def contribution(**changes):
    """With a certificate that says the same, or another one if nobody can state this."""
    doc = {"format": "packing-arena-contribution-1", "case": dict(CASE), "kind": "optimality"}
    if changes.get("kind", "optimality") == "optimality":
        doc["value"] = "3"
    doc.update(changes)
    if "certificate" not in doc:
        try:
            optimal = doc["kind"] == "optimality"
            claim = claim_of("dominsqu", 1, "optimal" if optimal else "lower_bound", doc["value" if optimal else "bound"])
        except Exception:
            claim = claim_of()
        doc["certificate"] = bundle_of(claim)
    return doc


class Outcome(unittest.TestCase):
    def check(self, expected, value, *cert, on_file=None, published=None):
        rec = record(value, on_file, published)
        self.assertTrue(check_record(rec).ok, check_record(rec).errors)
        self.assertEqual(outcome(submission(*cert), rec), expected, (value, cert))

    def test_exact_value(self):
        for expected, side in (("record", "2.9999989"), ("record", "2.9999999989"), ("coordinates", "2.999999999"), ("coordinates", "3-0." + "0" * 40 + "1"), ("coordinates", "3"), ("coordinates", "3+0." + "0" * 40 + "1"),
                               ("coordinates", "3.0000009999999999999999"), ("worse", "3.000001"), ("worse", "3.1")):
            self.check(expected, "3", side)

    def test_published_digits(self):
        for expected, side in (("record", "3.4999999999999999999"), ("coordinates", "3.5"), ("coordinates", "3.5009999999999999999"),
                               ("worse", "3.501"), ("worse", "3.5010000000001")):
            self.check(expected, "3.500+", side)

    def test_irrational_values(self):
        r2 = "Q(sqrt2)"
        for expected, value, side in (
                ("coordinates", "2*sqrt(2)", "sqrt(8)"), ("coordinates", "2*sqrt(2)", "4/sqrt(2)"),
                ("coordinates", "2*sqrt(2)", "sqrt(8)-0." + "0" * 60 + "1"), ("record", "2*sqrt(2)", "sqrt(8)-0.0000000011"), ("coordinates", "2*sqrt(2)", "2*sqrt(2)+0.0000009999999999999999999999"),
                ("worse", "2*sqrt(2)", "2*sqrt(2)+0.000001"), ("worse", "2*sqrt(2)", "2*sqrt(2)+0.0000010000000000000000000001"),
                ("coordinates", "2.828+", "sqrt(8)"), ("worse", "2.827+", "sqrt(8)"), ("record", "2.829+", "sqrt(8)")):
            self.check(expected, value, side, "1", r2)

    def test_value_outside_the_field_of_the_certificate(self):
        # sqrt(8) = 2.82842712474619009760...; (3+sqrt(7))/2 = 2.82287565553229529525... is in no field at all.
        for expected, value, side in (
                ("record", "sqrt(8)", "2.82842712374619009760"), ("coordinates", "sqrt(8)", "2.82842712374619009761"), ("coordinates", "sqrt(8)", "2.82842712474619009761"),
                ("coordinates", "sqrt(8)", "2.82842812474619009760"), ("worse", "sqrt(8)", "2.82842812474619009761"),
                ("record", "(3+sqrt(7))/2", "2.82287565453229529525"), ("coordinates", "(3+sqrt(7))/2", "2.82287565453229529526"), ("coordinates", "(3+sqrt(7))/2", "2.82287565553229529526"),
                ("coordinates", "(3+sqrt(7))/2", "2.82287665553229529525"), ("worse", "(3+sqrt(7))/2", "2.82287665553229529526")):
            self.check(expected, value, side)

    def test_equal_values_written_differently(self):
        for value, cert in (("3", ("6/2",)), ("3", ("1.5", "0.5")), ("5/2", ("1", "0.4")), ("sqrt(9)", ("3",)),
                            ("sqrt(6)*sqrt(6)/2", ("3",)), ("sqrt(6)/sqrt(3)*2", ("sqrt(8)", "1", "Q(sqrt2)")),
                            ("3", ("3*sqrt(2)", "sqrt(2)", "Q(sqrt2)")), ("1+sqrt(5)", ("8/(2*sqrt(5)-2)", "1", "Q(sin72)"))):
            self.check("coordinates", value, *cert)
            self.check("known", value, *cert, on_file=certificate(*cert))

    def test_certificate_on_file(self):
        on_file = certificate("3.0000005")
        for expected, side in (("coordinates", "3"), ("coordinates", "3.0000004989"), ("known", "3.0000004999999999999"), ("known", "3.0000005"),
                               ("known", "30000005/10000000"), ("known", "3.0000005000000000001"), ("known", "3.0000009"),
                               ("worse", "3.000001"), ("coordinates", "2.9999999999"), ("coordinates", "2.999999999"), ("record", "2.9999999989"), ("record", "2.999998")):
            self.check(expected, "3", side, on_file=on_file)

    def test_a_decimal_value_is_beaten_by_any_side_that_is_smaller(self):
        for expected, side in (("record", "3"), ("record", "3.04999901"), ("record", "3.0499999989"),
                               ("known", "3.0499999991"), ("known", "3.05"), ("known", "3.0500009"), ("worse", "3.050001"), ("worse", "3.0999")):
            self.check(expected, "3.05", side, on_file=certificate("3.05"))

    def test_the_coordinates_count_and_not_the_published_digits(self):
        # Coordinates of side 3.05 are there: whoever found this packing published "3.0+", and may not have gone lower.
        for expected, side in (("record", "2.9999999999999"), ("record", "3"), ("record", "3.0499999989"),
                               ("known", "3.0499999991"), ("known", "3.0500009"), ("worse", "3.050001"), ("worse", "3.0999"), ("worse", "3.1")):
            self.check(expected, "3.05", side, on_file=certificate("3.05"), published="3.0+")
        self.check("record", "61/20", "3.049", on_file=certificate("3.05"), published="3.05+")  # an exact value says it all

    def test_the_published_digits_count_when_the_coordinates_are_of_somebody_else(self):
        # The finder published "3.0+", and somebody else has made coordinates of side 3.05: the finder may have gone lower.
        other = dict(certificate("3.05"), credit={"name": "Zoe"})
        for expected, side in (("record", "2.9999999999999"), ("coordinates", "3"), ("coordinates", "3.0499999989"),
                               ("known", "3.0499999991"), ("known", "3.0500009"), ("worse", "3.050001"), ("worse", "3.1")):
            self.check(expected, "3.05", side, on_file=other, published="3.0+")
        self.check("record", "3.05", "3.0499999989", on_file=other)
        self.check("record", "61/20", "3.049", on_file=other, published="3.05+")

    def test_long_side_and_unit(self):
        side, unit = "3." + "0" * 197 + "1", "1." + "0" * 198
        self.check("coordinates", "3", side, unit)
        rep, _side = check_submission(submission(side, unit + "0"))  # nobody could read its value
        self.assertEqual(rep.errors, ["certificate: unit must have at most 200 characters"])

    def test_nested_roots_of_the_records(self):
        # The value published for two pentagons, and the same side as a packing of them would write it.
        value, side = "(1+sqrt(5))*(sqrt(250+110*sqrt(5))-5*(1+sqrt(5)))/8", "(1+sqrt(5))*(sqrt(10+2*sqrt(5))*sqrt(5)*(3+sqrt(5))/2-5-5*sqrt(5))/8"
        self.check("coordinates", value, side, "1", "Q(sin72)")
        self.check("coordinates", value, side + "-0." + "0" * 40 + "1", "1", "Q(sin72)")
        self.check("record", value, side + "-0.0000000011", "1", "Q(sin72)")

    def test_divisor_close_to_zero(self):
        # sqrt(2) minus its first 100 digits: 64 bits cannot tell it from zero.
        tiny = "(sqrt(2)-1.4142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415727)"
        self.assertEqual(side_against(certificate_side(certificate("2.8228757*%s/%s" % (tiny, tiny))), "(3+sqrt(7))/2"), "rounded")

    def test_from_which_side_a_packing_brings_nothing(self):
        for value, cert, published in (("3", None, None), ("3.500+", None, None), ("2*sqrt(2)", None, None), ("3", ("3",), None),
                                       ("3", ("3.0000005",), None), ("3", ("3.0000000001",), None), ("2*sqrt(2)", ("2*sqrt(2)", "1", "Q(sqrt2)"), None),
                                       ("sqrt(8)", ("2*sqrt(2)", "1", "Q(sqrt2)"), None), ("sqrt(8)", ("2.828427124747",), None),
                                       ("3.0005", ("3.0005",), "3.000+"), ("6.001/2", ("6.001", "2"), None),
                                       ("3", ("3*({0})/(sqrt(1/9)-1/3+{0})".format("1/1" + 25 * "0"),), None)):
            rec = record(value, cert and certificate(*cert), published)
            self.assertTrue(check_record(rec).ok, check_record(rec).errors)
            limit = useless_from(rec)
            for step in ("0", "1/10000000000000", "1/10000000000", "1/2000000000", "1/100000000", "1/1000000", "1/1000", "1/2"):
                side = "%d/%d" % limit.as_integer_ratio()
                self.assertIn(outcome(submission("%s+%s" % (side, step)), rec), ("known", "worse"), (value, cert, step))
                if step not in ("0", "1/10000000000000", "1/10000000000", "1/2000000000"):  # the exact limit may be 1e-9 lower
                    self.assertIn(outcome(submission("%s-%s" % (side, step)), rec), ("record", "coordinates"), (value, cert, step))
            if "sqrt" not in value:  # the exact value itself may be new
                self.assertEqual(outcome(submission(value.rstrip("+")), rec) in ("known", "worse"), Fraction(value_interval(value)[0]) >= limit, (value, cert))

    def test_refused(self):
        for bad in (submission("1.9"), {}, None, dict(submission("3"), case=dict(CASE, n=2))):
            with self.assertRaises(ValueError):
                outcome(bad, record("3"))
        two = dict(submission("3"), case=dict(CASE, n=2))
        two["certificate"]["placements"].append({"x": "1", "y": "3/2"})
        with self.assertRaises(ValueError):  # valid, but about another case
            outcome(two, record("3"))

    def test_the_verifier_ties_the_same_sides(self):
        for value, side, ok in (("3", "3", True), ("3", "3.000000999", True), ("3", "3.000001", False), ("3", "2.999999999", False),
                                ("3.5+", "3.5", False), ("3.5", "3.5", True), ("3.5", "7/2", True), ("3.5", "3.5000000001", False), ("3.5", "3.4999999999", False),
                                ("(3+sqrt(7))/2", "2.8228757", True), ("(3+sqrt(7))/2", "2.822877", False)):
            self.assertEqual(check_record(record(value, certificate(side))).ok, ok, (value, side))


class Contribution(unittest.TestCase):
    def errors(self, rec=None, **changes):
        return check_contribution(contribution(**changes), rec).errors

    def test_valid(self):
        self.assertEqual(self.errors(), [])
        rep = check_contribution(contribution(kind="lower_bound", bound="15/2"), record("7.927+"))
        self.assertEqual((rep.errors, rep.notes[1:]), ([], ["lower bound 15/2, record 7.927+"]))

    def test_value_of_a_proof_of_optimality(self):
        self.assertEqual(self.errors(record("3")), [])
        self.assertEqual(self.errors(record("2.9")), ["value: the proof is about the value 3, and the record is now 2.9"])
        for value in (None, 3, [], {}, True):
            self.assertEqual(len(self.errors(value=value)), 1, value)
        self.assertEqual(self.errors(kind="lower_bound", bound="2", value="3"), ["value: a proof of kind lower_bound has no value"])
        self.assertLess(len(self.errors(record("3"), value="\ud800" * 100_000)[0]), 200)

    def test_bound_above_the_packing_on_file(self):
        rec = record("2.50001", certificate("2.50001"), "2.5+")
        self.assertTrue(check_record(rec).ok)
        for bound, ok in (("2.5", True), ("2.50001", True), ("2.500010000001", False), ("2.59", False)):
            self.assertEqual(not self.errors(rec, kind="lower_bound", bound=bound), ok, bound)

    def test_optimality_is_noted(self):
        self.assertEqual(check_contribution(contribution(), record("3")).notes[1:], ["optimality, record 3"])

    def test_bound_against_the_record(self):
        for value, bound, ok in (("3", "3", True), ("3", "sqrt(9)", True), ("3", "2.9999999999", True), ("3", "3.0000000001", False),
                                 ("2*sqrt(2)", "sqrt(8)", True), ("2*sqrt(2)", "sqrt(8)+0.0000000000000000000000000001", False),
                                 ("3.5+", "3.5", True), ("3.5+", "3.59999", True), ("3.5+", "3.6", False),
                                 ("(3+sqrt(7))/2", "3/2+sqrt(7)/2", True), ("(3+sqrt(7))/2", "2.82287565553229529526", False)):
            self.assertEqual(not self.errors(record(value), kind="lower_bound", bound=bound), ok, (value, bound))

    def test_bad_bounds(self):
        for bound in (None, 7.5, 7, True, float("nan"), [], {}, [["7"]], "", " ", "7.5+", "1e3", "0x7", "seven", "0", "-7", "1/0", "sqrt(-1)",
                      "sqrt(2)-sqrt(2)", "7\n", "7\u00a0", "\u0667", "2" * 201, "9" * 200_000, "(" * 100 + "7" + ")" * 100, "(" * 100_000, "-" * 199 + "7",
                      "1/(sqrt(7)*sqrt(7)-7)", "sqrt(sqrt(2)-1.4142135623730950488016887242097)", "sqrt(sqrt(7)-2.6457513110645905905016157536393)"):
            self.assertTrue(self.errors(kind="lower_bound", bound=bound), bound)
            self.assertTrue(self.errors(record("3"), kind="lower_bound", bound=bound), bound)
        self.assertTrue(self.errors(kind="lower_bound"))
        self.assertTrue(self.errors(bound="2"))
        self.assertTrue(self.errors(bound=None))

    def test_a_bound_in_no_field_does_not_hang(self):
        start = time.monotonic()
        self.assertEqual(self.errors(record("3"), kind="lower_bound", bound="3*" + "*".join(["sqrt(7)/sqrt(7)"] * 12)), [])
        self.assertLess(time.monotonic() - start, 30)

    def test_links(self):
        for url, host in (("https://arxiv.org/abs/2601.00001v2", "arxiv.org"), ("https://hal.science/hal-01234567", "hal.science"),
                          ("https://github.com/a/b/blob/main/proof.pdf#page=3", "github.com"), ("https://zenodo.org?q=1", "zenodo.org"),
                          ("HTTPS://Arxiv.ORG", "arxiv.org"), ("https://example.org:8443/x", "example.org"), ("https://web.archive.org/x@y", "web.archive.org"),
                          ("https://fr.wikipedia.org/wiki/Th\u00e9or\u00e8me", "fr.wikipedia.org"), ("https://a.org:65535", "a.org"),
                          ("https://a.org/" + "x" * 486, "a.org")):
            self.assertEqual(link_host(url), host, url)
            self.assertEqual(self.errors(paper=url), [])

    def test_bad_links(self):
        for url in (None, 1, True, float("nan"), [], ["https://arxiv.org"], {"url": "https://arxiv.org"}, "", "arxiv.org/abs/1", "//arxiv.org",
                    "http://arxiv.org/", "ftp://arxiv.org/", "javascript:alert(1)", "javascript://arxiv.org/%0aalert(1)", "data:text/html,x", "file:///etc/passwd",
                    "https:arxiv.org", "https:/arxiv.org", "https://", "https:///arxiv.org", "https://localhost/", "https://arxiv/", "https://.org/", "https://arxiv..org/",
                    "https://arxiv.org./", "https://127.0.0.1/", "https://127.1/", "https://1.2.3.0x4/", "https://2130706433/", "https://[::1]/", "https://[::ffff:1.2.3.4]/",
                    "https://user:secret@arxiv.org/", "https://user@arxiv.org/", "https://arxiv.org@example.org/", "https://arxiv.org:443@example.org/",
                    "https://example.org\\@arxiv.org/", "https://arxiv.org:port/", "https://arxiv.org:/", "https://arxiv%2eorg/", "https://arxiv.org\u2215x.example/",
                    "https://\u0430rxiv.org/", "https://ar\u212aiv.org/", "http\u017f://arxiv.org/", "https://arxiv\u3002org/", "https://arxiv.org/a b", " https://arxiv.org/",
                    "https://arxiv.org/ ", "https://arxiv.org/\n", "https://arxiv.org/\t", "https://arxiv.org/\x00", "https://arxiv.org/\x7f", "https://arxiv.org/\x85",
                    "https://arxiv.org/\u00a0", "https://arxiv.org/\u2028", "https://arxiv.org/\u202egpj", "https://arxiv.org/\u200b", "https://arxiv.org/\ud800",
                    "https://a.org:65536/", "https://a.org:99999/", "https://xn--bcher-kva.example/", "https://XN--a.com/", "https://www.xn--rxiv-53d.org/", "https://a.xn--p1ai/",
                    "https://a.org/" + "x" * 487, "https://" + "a" * 200_000, "https://" + "a." * 240 + "1"):
            self.assertTrue(self.errors(paper=url), ascii(url)[:80])

    def test_case(self):
        for case in (None, [], "domino", {}, dict(CASE, n=True), dict(CASE, n=1.0), dict(CASE, n="1"), dict(CASE, n=0), dict(CASE, n=-1), dict(CASE, n=float("nan")),
                     dict(CASE, n=[1]), dict(CASE, n=2001), dict(CASE, n=10 ** 4000), dict(CASE, piece=["domino"]), dict(CASE, piece={}), dict(CASE, piece=None),
                     dict(CASE, piece="cube"), dict(CASE, container="ellipse"), dict(CASE, container=[]), dict(CASE, m=1), {"piece": "domino", "n": 1}):
            for rec in (None, record("3")):
                self.assertTrue(self.errors(rec, case=case), ascii(case)[:80])
        self.assertTrue(self.errors(record("3"), case=dict(CASE, n=2)))  # the record of another case

    def test_kind_and_keys(self):
        for kind in (None, 1, True, [], {}, ["optimality"], "Optimality", "optimality ", "record", "x" * 200_000):
            self.assertTrue(self.errors(kind=kind), ascii(kind)[:80])
        for key in ("value", "", "\ud800", "x" * 200_000, "certificate", "url", "author", "comment"):
            errors = self.errors(**{key: 1})
            self.assertEqual(len(errors), 1)
            self.assertLess(len(errors[0]), 300)
            errors[0].encode("ascii")

    def test_any_json(self):
        nested = json.loads("[" * 500 + "]" * 500)
        junk = [None, True, False, 0, 1.5, float("nan"), float("inf"), 10 ** 4000, "", "x" * 200_000, "\ud800\x00", [], {}, nested, [[1], {"a": nested}],
                {"format": "packing-arena-contribution-1"}, {"name": nested, "paper": nested}]
        for value in junk:
            if value != {"format": "packing-arena-contribution-1"}:
                self.assertFalse(check_contribution(value).ok)
            for key in ("format", "case", "kind", "bound", "certificate", "paper", "other"):
                for kind in ("optimality", "lower_bound"):
                    for rec in (None, record("3.5+"), record("2*sqrt(2)")):
                        rep = check_contribution(contribution(**dict({"kind": kind}, **{key: value})), rec)
                        self.assertFalse(rep.ok, (key, ascii(value)[:80]))
                        json.dumps(rep.to_json())
                        self.assertLess(sum(map(len, rep.errors)), 2000)


class CommandLine(unittest.TestCase):
    def test_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "deposit.json")
            # Against the record that comes with the program: 2.
            for text, ok in ((json.dumps(contribution(value="2")), True), (json.dumps(contribution()), False), (json.dumps(contribution(value="2", paper="http://arxiv.org")), False),
                             ('{"format": "packing-arena-contribution-1", "case": NaN}', False), ("[" * 200_000, False),
                             ('{"format": ' + "[" * 500 + "]" * 500 + "}", False), ('{"format": "\\ud800"}', False)):
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
                self.assertEqual(check_file(path).ok, ok, text[:80])
                r = subprocess.run([sys.executable, "-m", "packing_verify", path], cwd=ROOT, capture_output=True, text=True)
                self.assertEqual((r.returncode, r.stderr), (0 if ok else 1, ""), text[:80])

    def test_many_files_are_shared_between_processes(self):
        with tempfile.TemporaryDirectory() as tmp:
            for i in range(150):
                with open(os.path.join(tmp, "%d.json" % i), "w", encoding="utf-8") as f:
                    json.dump(contribution(value="2", **({} if i != 120 else {"paper": "http://arxiv.org"})), f)
            r = subprocess.run([sys.executable, "-m", "packing_verify", "--quiet", tmp], cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual((r.returncode, r.stderr), (1, ""))
        self.assertIn("120.json", r.stdout)
        self.assertIn("150 file(s), 1 invalid", r.stdout)


if __name__ == "__main__":
    unittest.main()
