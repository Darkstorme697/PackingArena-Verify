import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))

import add_deposit  # noqa: E402
from packing_verify.records import check_record  # noqa: E402

TANS = json.loads((ROOT / "data/records/tans-in-square/8.json").read_text(encoding="utf-8"))


def deposit(**changes):
    cert = {k: v for k, v in TANS["best"]["certificate"].items() if k not in ("credit", "note")}
    d = {"id": 7, "created_at": "2026-12-21T20:53:00+00:00", "display_name": "Ada",
         "payload": {"format": "packing-arena-submission-1", "case": dict(TANS["case"]), "certificate": cert}}
    d.update(changes)
    return d


def record(value, certificate=None):
    r = copy.deepcopy(TANS)
    r["best"] = {"value": value, "status": "found", "holder": "Bob", "date": "2020", "sources": [{"name": "Somewhere"}]}
    if certificate:
        r["best"]["certificate"] = certificate
    return r


class AddDeposit(unittest.TestCase):
    def test_better_value_becomes_the_record(self):
        new, _ = add_deposit.merge(record("2.1+"), deposit())
        self.assertEqual((new["best"]["value"], new["best"]["holder"], new["best"]["date"]), ("2", "Ada", "2026-12-21"))
        self.assertEqual(new["history"][0]["holder"], "Bob")
        self.assertTrue(check_record(new).ok)

    def test_same_value_adds_missing_coordinates_only(self):
        for value in ("2", "2.00+"):
            new, _ = add_deposit.merge(record(value), deposit())
            self.assertEqual((new["best"]["value"], new["best"]["holder"]), (value, "Bob"))
            self.assertEqual(new["best"]["certificate"]["credit"]["name"], "Ada")
            self.assertEqual(new["history"], [])

    def test_refused(self):
        overlap = deposit()
        overlap["payload"]["certificate"]["placements"] = [{"x": "1/2", "y": "1/2"}] * 8
        filled = record("2.1+")
        filled["credits"]["lower_bound"] = {"name": "Eve"}
        for rec, dep in ((TANS, deposit()), (record("1.9+"), deposit()), (record("2.1+"), overlap),
                         (record("2.1+"), deposit(display_name=" ")), (filled, deposit())):
            with self.assertRaises(add_deposit.Refused):
                add_deposit.merge(rec, dep)

    def test_value_expression(self):
        for cert, value in (({"side": "2"}, "2"), ({"side": "1", "unit": "0.126"}, "1/0.126"),
                            ({"side": "1", "unit": "0.1*sqrt(3)"}, "1/(0.1*sqrt(3))"), ({"side": "1/2", "unit": "3"}, "(1/2)/3")):
            self.assertEqual(add_deposit.proved_value(cert), value)

    def test_file_is_written_only_when_accepted(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp)
            (data / "families.json").write_text((ROOT / "data/families.json").read_text(encoding="utf-8"), encoding="utf-8")
            path = data / "records/tans-in-square/8.json"
            path.parent.mkdir(parents=True)
            path.write_text(json.dumps(record("2.1+")), encoding="utf-8")
            dep = data / "deposit.json"
            dep.write_text(json.dumps(deposit()), encoding="utf-8")
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 0)
            accepted = path.read_bytes()
            self.assertEqual(add_deposit.main([str(dep), "--data", tmp]), 1)
            self.assertEqual(path.read_bytes(), accepted)


if __name__ == "__main__":
    unittest.main()
