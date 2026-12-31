"""tools/storage.py, against a storage on this computer that refuses what is not signed."""
import calendar
import http.server
import json
import os
import re
import sys
import threading
import time
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import storage  # noqa: E402

CERTIFICATE = {"side": "2", "placements": [{"x": "1", "y": "1/2"}], "note": "\u00e9"}


class Bucket(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    files, broken, seen = {}, [], []

    def answer(self):
        body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        self.seen.append((self.client_address[1], self.command, self.path))
        if self.broken:
            what = self.broken.pop(0)
            if what == "cut":
                self.close_connection = True
                return None
            return self.say(what)
        # Signed again here, from what has arrived: another key, name, body or time would give another signature.
        at = calendar.timegm(time.strptime(self.headers["x-amz-date"], "%Y%m%dT%H%M%SZ"))
        if storage.signed(self.command, self.headers["Host"], self.path, body, at, "the-key", "the-secret")["Authorization"] != self.headers["Authorization"]:
            return self.say(403)
        if self.command == "PUT":
            self.files[self.path] = body
            return self.say(200)
        if self.command == "DELETE":
            self.files.pop(self.path, None)
            return self.say(204)
        return self.say(200, self.files[self.path]) if self.path in self.files else self.say(404, b"<Error><Code>NoSuchKey</Code></Error>")

    def say(self, status, body=b""):
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    do_GET = do_PUT = do_DELETE = answer

    def log_message(self, *_):
        pass


class Storage(unittest.TestCase):
    def setUp(self):
        Bucket.files, Bucket.broken, Bucket.seen = {}, [], []
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Bucket)
        server.daemon_threads = True
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        env = {"R2_BUCKET": "http://127.0.0.1:%d/deposits" % server.server_port, "R2_KEY": "the-key", "R2_SECRET": "the-secret"}
        self.addCleanup(mock.patch.stopall)
        mock.patch.dict(os.environ, env).start()
        mock.patch.object(storage, "OPEN", threading.local()).start()
        self.addCleanup(lambda opened=storage.OPEN: getattr(opened, "one", None) and opened.one.close())
        self.counted = mock.Mock()
        self.waits = mock.patch.object(storage.time, "sleep").start()

    def test_the_signature_of_the_documentation(self):
        text = "AWS4-HMAC-SHA256\n20150830T123600Z\n20150830/us-east-1/iam/aws4_request\nf536975d06c0309214f805bb90ccff089219ecd68b2577efef23edd43b7e1a59"
        self.assertEqual(storage.signature("wJalrXUtnFEMI/K7MDENG+bPxRfiCYEXAMPLEKEY", "20150830/us-east-1/iam/aws4_request", text),
                         "5d672d79c15b13162d9279b0855cfba6789a8edb4c82c400e06b5924a6f2b5d7")

    def test_a_file(self):
        self.assertIsNone(storage.get(7))
        storage.put(7, CERTIFICATE, self.counted)
        self.assertEqual(list(Bucket.files), ["/deposits/7.json"])
        self.assertEqual(json.loads(Bucket.files["/deposits/7.json"]), CERTIFICATE)
        self.assertEqual(storage.get(7), CERTIFICATE)
        storage.put(7, {"side": "1"}, self.counted)
        self.assertEqual(storage.get(7), {"side": "1"})
        storage.delete(7)
        storage.delete(7)
        self.assertIsNone(storage.get(7))
        self.assertEqual(len({port for port, *_ in Bucket.seen}), 1)  # one connection for all of it
        self.waits.assert_not_called()

    def test_another_key(self):
        with mock.patch.dict(os.environ, {"R2_SECRET": "another"}), self.assertRaisesRegex(urllib.error.HTTPError, "403") as wrong:
            storage.put(7, CERTIFICATE, self.counted)
        self.assertEqual((Bucket.files, len(Bucket.seen)), ({}, 1))  # to ask again would not help
        self.assertIsNone(re.search("127|secret|the-key", str(wrong.exception) + wrong.exception.url))

    def test_a_bucket_that_is_not_there(self):
        """Not a file that is missing: the deposits would be refused for it."""
        Bucket.broken = [404]
        with self.assertRaisesRegex(urllib.error.HTTPError, "404"):
            storage.get(7)

    def test_a_storage_that_stumbles(self):
        Bucket.broken = [503, "cut"]
        storage.put(7, CERTIFICATE, self.counted)
        self.assertEqual((storage.get(7), [c.args for c in self.waits.call_args_list]), (CERTIFICATE, [(1,), (5,)]))
        self.assertEqual(self.counted.call_count, 3)  # what is sent again may be paid again
        self.counted.side_effect = RuntimeError("no more")
        with self.assertRaisesRegex(RuntimeError, "no more"):
            storage.put(8, CERTIFICATE, self.counted)
        self.assertEqual(list(Bucket.files), ["/deposits/7.json"])
        for broken, error in (([500] * 3, "500"), (["cut"] * 3, "")):
            Bucket.broken = list(broken)
            with self.assertRaisesRegex((OSError, storage.http.client.HTTPException), error):
                storage.get(7)
        self.assertEqual(storage.get(7), CERTIFICATE)

    def test_a_connection_that_said_nothing_for_long(self):
        storage.put(7, CERTIFICATE, self.counted)
        with mock.patch.object(storage, "IDLE_S", -1):
            storage.get(7)
        self.assertEqual(len({port for port, *_ in Bucket.seen}), 2)

    def test_which_deposits_have_a_file(self):
        packing = {"format": "packing-arena-submission-1", "certificate": {"side": "2"}}
        self.assertTrue(storage.has(packing))
        self.assertTrue(storage.has(dict(packing, certificate={})))
        for payload in (None, 5, [packing], {}, dict(packing, certificate="x"), dict(packing, certificate=CERTIFICATE), dict(packing, format="packing-arena-contribution-1"),
                        {"certificate": {}}, {"format": packing["format"]}):
            self.assertFalse(storage.has(payload), payload)
        # The owner of the site has some whole in the database; a check has none.
        self.assertTrue(storage.takes(dict(packing, certificate=CERTIFICATE)))
        self.assertFalse(storage.takes(dict(packing, format="packing-arena-contribution-1")))


if __name__ == "__main__":
    unittest.main()
