"""The coordinates of the packings that are sent, until they are published: a private bucket of Cloudflare R2, where to read costs
nothing. The database of the site has the rest of these deposits. One file for each, its certificate, which the site writes there
(/api/submit) before the database says that the deposit waits.

Environment, secrets of this repository:
  R2_BUCKET          address of the bucket: https://<account>.eu.r2.cloudflarestorage.com/<bucket>
  R2_KEY, R2_SECRET  a key that reads and writes the files of this bucket, and does nothing else
Standard library only. The signature: https://docs.aws.amazon.com/IAM/latest/UserGuide/reference_sigv-create-signed-request.html
"""

import hashlib
import hmac
import http.client
import json
import os
import re
import threading
import time
import urllib.error
import urllib.parse

WAITS_S = (1, 5)  # before asking again
IDLE_S = 60  # then the other side may have closed the connection
OPEN = threading.local()


def signature(secret, scope, text):
    key = b"AWS4" + secret.encode()
    for part in scope.split("/"):
        key = hmac.digest(key, part.encode(), "sha256")
    return hmac.new(key, text.encode(), "sha256").hexdigest()


def signed(method, host, path, body, now, key, secret):
    """The headers of a request, which prove that it comes from the holder of the key."""
    at, digest = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime(now)), hashlib.sha256(body).hexdigest()
    headers = {"host": host, "x-amz-content-sha256": digest, "x-amz-date": at}
    names, scope = ";".join(headers), at[:8] + "/auto/s3/aws4_request"
    asked = "\n".join([method, path, "", *("%s:%s" % h for h in headers.items()), "", names, digest])
    text = "\n".join(["AWS4-HMAC-SHA256", at, scope, hashlib.sha256(asked.encode()).hexdigest()])
    return dict(headers, Authorization="AWS4-HMAC-SHA256 Credential=%s/%s, SignedHeaders=%s, Signature=%s" % (
        key, scope, names, signature(secret, scope, text)))


def once(method, name, body):
    """The answer to a request. Each thread keeps its connection open, unless something went wrong."""
    site = urllib.parse.urlsplit(os.environ["R2_BUCKET"].rstrip("/"))
    path = urllib.parse.quote("%s/%s" % (site.path, name))
    one, OPEN.one = getattr(OPEN, "one", None), None
    if one and time.monotonic() - OPEN.used > IDLE_S:
        one.close()
        one = None
    one = one or (http.client.HTTPSConnection if site.scheme == "https" else http.client.HTTPConnection)(site.netloc, timeout=60)
    try:
        one.request(method, path, body, signed(method, site.netloc, path, body, time.time(), os.environ["R2_KEY"], os.environ["R2_SECRET"]))
        r = one.getresponse()
        said = r.read()
    except BaseException:
        one.close()
        raise
    OPEN.one, OPEN.used = one, time.monotonic()
    if r.status >= 300:  # without the address, which names the account
        why = re.search(rb"<Code>(\w+)</Code>", said)
        raise urllib.error.HTTPError(name, r.status, why[1].decode() if why else r.reason, r.headers, None)
    return said


def request(method, name, body=b"", before=lambda: None):
    """The same, asked three times at most, after `before` each time: to do any of this twice changes nothing."""
    for wait_s in (*WAITS_S, None):
        before()
        try:
            return once(method, name, body)
        except (http.client.HTTPException, OSError) as e:
            if wait_s is None or isinstance(e, urllib.error.HTTPError) and e.code < 500 and e.code != 429:
                raise
            time.sleep(wait_s)


def name_of(deposit):
    return "%d.json" % deposit


def takes(payload):
    """Does the site write a file for this deposit? The database has the whole of a proof."""
    return isinstance(payload, dict) and payload.get("format") == "packing-arena-submission-1" and isinstance(payload.get("certificate"), dict)


def has(payload):
    """Are the coordinates of this deposit here? Those of a packing that is left to the owner of the site are back in the database."""
    return takes(payload) and "placements" not in payload["certificate"]


def put(deposit, certificate, count):
    """Writes a file. `count` is called each time that one is sent: they are the only thing here that may have to be paid."""
    request("PUT", name_of(deposit), json.dumps(certificate, separators=(",", ":")).encode(), count)


def get(deposit):
    """The certificate, or None when there is no such file. Anything else that is not found, such as the bucket, is a fault here."""
    try:
        return json.loads(request("GET", name_of(deposit)))
    except urllib.error.HTTPError as e:
        if e.msg == "NoSuchKey":
            return None
        raise


def delete(deposit):
    request("DELETE", name_of(deposit))
