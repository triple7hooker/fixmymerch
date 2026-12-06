#!/usr/bin/env python3
"""FixMyMerch(TM) — fixmymerch.com (production site).

A print-on-demand seller uploads their own design images (individual
files or a .zip) plus an optional listing file (CSV or Markdown with
title/tags), and gets a plain-language catalog health report back as a
web page and a downloadable Markdown file.

Built on the Python standard library ONLY (http.server) — no Flask, no
pip installs — so any small host can run it with one command. The
checking itself is done by the seller checker script, invoked as a
subprocess:
    catalog_health_check_seller.py   (same folder, or the folder above)

Safety rules baked in:
  * Only image files (.png/.jpg/.jpeg/.webp), .csv/.md listing files,
    and .zip archives are accepted. Everything else is rejected.
  * Upload size caps: request body, per-file, per-zip, file count.
  * Filenames are sanitized to a plain basename; zip members are
    flattened to basenames (no path traversal / zip-slip).
  * Uploaded files are never executed — images are only opened by
    Pillow inside the checker; listing files are only parsed as text.
  * Each job gets its own folder; uploaded images are DELETED as soon
    as the check finishes. Only the report is kept, and the whole job
    folder is swept after JOB_TTL_SECONDS.
  * The email address is stored only in the job's meta file so the
    results page can show who the report is for. The site does NOT
    send email and does NOT share the address anywhere.
  * The site never asks for a store password and never logs into
    anyone's store. It works only from the files a seller uploads.

Run:  python3 app.py [--port 8765] [--host 127.0.0.1]
      PORT / HOST environment variables are also respected (hosts
      like Render/Fly set PORT automatically).
"""
import argparse
import html
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
import uuid
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

# ---------------------------------------------------------------- config
BASE_DIR = Path(__file__).resolve().parent
_LOCAL_CHECKER = BASE_DIR / "catalog_health_check_seller.py"
CHECKER = _LOCAL_CHECKER if _LOCAL_CHECKER.exists() else (
    BASE_DIR.parent / "catalog_health_check_seller.py")
LOGO_FILE = BASE_DIR / "assets" / "logo.png"
JOBS_DIR = BASE_DIR / "jobs"

STRIPE_LINK = "https://buy.stripe.com/7sY4gz7M2cRIeBcgVM0gw00"

IMG_EXTS = {".png", ".jpg", ".jpeg", ".webp"}
LISTING_EXTS = {".csv", ".md"}
MAX_BODY_BYTES = 250 * 1024 * 1024      # whole request
MAX_FILE_BYTES = 60 * 1024 * 1024       # one uploaded file
MAX_ZIP_BYTES = 200 * 1024 * 1024       # the zip file itself (4500px PNGs are big)
MAX_ZIP_UNPACKED = 500 * 1024 * 1024    # total extracted from a zip
MAX_IMAGES = 300                        # designs per check
CHECK_TIMEOUT = 900                     # seconds for the checker run
JOB_TTL_SECONDS = 30 * 60               # job folders swept after this

EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
JOBID_RE = re.compile(r"^[0-9a-f]{32}$")

# ---------------------------------------------------------------- pages
CSS = """
:root{--ink:#1c2430;--muted:#5b6a7a;--brand:#00019B;--brand-dark:#00016e;
--accent:#FD7601;--accent-dark:#d96401;--bg:#f4f5fb;--card:#ffffff;
--line:#d9dcea;--warn:#b45309}
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,'Segoe UI',
Roboto,Helvetica,Arial,sans-serif;background:var(--bg);color:var(--ink)}
header{background:var(--brand);color:#fff;padding:30px 20px 26px;
text-align:center}
.wrap{max-width:880px;margin:0 auto;padding:0 20px}
.logo-img{max-width:520px;width:100%;height:auto}
.tagline{margin-top:10px;color:#d5d8ff;font-size:17px}
main .wrap{padding-top:26px;padding-bottom:40px}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;
padding:22px 24px;margin-bottom:20px}
h1{font-size:26px;margin:0 0 10px}h2{font-size:20px;margin:0 0 10px}
p{line-height:1.55}.muted{color:var(--muted)}
.steps{display:flex;gap:14px;flex-wrap:wrap;margin:14px 0 4px}
.step{flex:1;min-width:180px;background:#eef0ff;border:1px solid var(--line);
border-radius:10px;padding:12px 14px}
.step b{color:var(--brand)}
.checks{list-style:none;padding:0;margin:10px 0 0}
.checks li{margin:0 0 12px;padding-left:28px;position:relative;line-height:1.5}
.checks li:before{content:"\\2713";position:absolute;left:0;top:0;
color:var(--accent-dark);font-weight:800}
.checks b{color:var(--brand)}
label{display:block;font-weight:600;margin:14px 0 6px}
input[type=email],input[type=text]{width:100%;padding:10px 12px;font-size:15px;
border:1px solid #b9bed6;border-radius:8px}
input[type=file]{width:100%;padding:10px;border:1px dashed #9aa3cc;
border-radius:8px;background:#fbfbff}
button.go{margin-top:20px;background:var(--brand);color:#fff;border:0;
padding:13px 26px;font-size:16px;font-weight:700;border-radius:9px;cursor:pointer}
button.go:hover{background:var(--brand-dark)}
.price{font-size:30px;font-weight:800}
.err{background:#fdf0ec;border:1px solid #f0c4b4;color:#8a2b12;
border-radius:10px;padding:14px 16px;margin-bottom:18px}
footer{color:var(--muted);font-size:13px;padding:0 20px 30px;text-align:center}
.report h1{font-size:22px}.report h2{margin-top:22px;border-bottom:2px solid
var(--line);padding-bottom:4px}.report h3{margin-top:16px;font-size:16px}
.report li{margin:5px 0;line-height:1.5}.report p{margin:8px 0}
a.btn{display:inline-block;background:var(--brand);color:#fff;text-decoration:
none;padding:11px 20px;border-radius:9px;font-weight:700}
a.btn.sub{background:var(--accent);color:#fff;font-size:17px;
padding:14px 30px}
a.btn.sub:hover{background:var(--accent-dark)}
.free{display:inline-block;background:var(--accent);color:#fff;font-weight:800;
border-radius:8px;padding:3px 12px;font-size:14px;letter-spacing:.4px;
vertical-align:middle;margin-left:8px}
.small{font-size:13px}
"""

PAGE_HEAD = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} — FixMyMerch&trade;</title>
<link rel="icon" type="image/png" href="/logo.png">
<style>{css}</style></head><body>
<header><div class="wrap"><img class="logo-img" src="/logo.png"
alt="FixMyMerch">
<div class="tagline">The catalog health check for print-on-demand sellers.</div>
</div></header><main><div class="wrap">
"""

PAGE_FOOT = """</div></main>
<footer><div class="wrap">FixMyMerch&trade; &middot; fixmymerch.com &middot;
<a href="/author">About the founder</a> &middot;
We work from your own files — no store login, no password, ever.
Your uploaded images are deleted as soon as your check finishes.</div></footer>
</body></html>"""

SUBSCRIBE_CARD = f"""
<div class="card">
<h2>Keep your catalog healthy, automatically</h2>
<p class="price">FixMyMerch&trade; — $14.99/month</p>
<p>Ongoing monitoring for your whole catalog: new uploads checked before
they go live, duplicates and tag problems caught early, and a fresh health
report whenever you add designs.</p>
<p><b>One subscription covers YOU &mdash; not your stores.</b> Redbubble,
TeePublic, Etsy, Printify &mdash; every store you own is covered under the
same $14.99/month. No per-store fees, ever.</p>
<p><a class="btn sub" href="{STRIPE_LINK}" target="_blank"
rel="noopener">Subscribe — $14.99/month</a></p>
<p class="muted small">Secure checkout by Stripe. Cancel anytime.</p>
</div>
"""


def teepublic_pending_page() -> bytes:
    body = """
<div class="card">
<h1>Why is my TeePublic account still &ldquo;Pending&rdquo;?</h1>
<p class="muted">Short answer: for most sellers, the review hasn't actually
started yet — because one piece of the store profile is missing. Here's
how it works, in plain language.</p>
<h2>Pending means you can sell — but nobody can find you</h2>
<p>While your account category says <b>Pending</b>, your designs sell only
to people who arrive by a direct link. Your store does <b>not</b> appear
in TeePublic's search. That's the whole ballgame: a store nobody can
search is a store that depends on you hand-carrying every visitor.</p>
<h2>What the review is deciding</h2>
<p>When the review finishes, TeePublic puts your account in one of two
categories:</p>
<ul>
<li><b>Artisan</b> — about $4 per shirt, and your designs show up in
TeePublic search.</li>
<li><b>Apprentice</b> — about $3 per shirt, and your designs do
<b>not</b> show up in search.</li>
</ul>
<p>The decision rests on your designs and your store — not on how many
sales you've made. Asking support to change the outcome doesn't work;
the review is the review.</p>
<h2>The part almost nobody tells you: the review starts with a
COMPLETE profile</h2>
<p>TeePublic's own guidance says the classification review is triggered
once your profile is complete:</p>
<ul>
<li>a profile picture,</li>
<li>a store banner,</li>
<li>a bio,</li>
<li>your social links, and</li>
<li>at least 10 designs live.</li>
</ul>
<p>Miss one piece and the clock may never start. The piece sellers miss
most is the <b>banner</b> — it's set from your storefront page (hover the
cover area and choose Edit Cover), not from the account settings form,
so plenty of sellers think they've finished when they haven't.</p>
<h2>A true story — ours</h2>
<p>FixMyMerch was built by a working TeePublic seller whose account sat
at Pending for days. Everything looked done: photo, bio, links, dozens
of designs live. The one missing piece was the banner. Once the banner
went up, the profile was finally complete — and the review clock could
start. TeePublic then answers within about <b>3 business days</b>.</p>
<h2>What to do, step by step</h2>
<ul>
<li>Open your storefront and check every piece above — especially the
banner.</li>
<li>Give it about 3 business days from the day the profile became
complete.</li>
<li>Check your category in <b>Account Settings</b> — that's where the
answer shows up.</li>
<li>Still Pending after that? Send <b>one</b> support message asking
them to confirm the review actually ran. That's a fair question, and
it's the only one support can help with.</li>
</ul>
<h2>While you wait: fix what you can control</h2>
<p>Pending is a good time to clean your catalog — too many tags, the
same design uploaded twice, artwork that gets cropped on phone cases.
That's exactly what our free catalog health check looks for, and it
works from your own files: no store login, no password, ever.</p>
<p><a class="btn" href="/">Run the free health check</a></p>
</div>
""" + SUBSCRIBE_CARD
    return (PAGE_HEAD.format(title="Why is my TeePublic account still Pending?", css=CSS) + body + PAGE_FOOT).encode("utf-8")


def author_page() -> bytes:
    body = """
<div class="card">
<h1>Randy Payne — Author</h1>
<p class="muted">Official author page of Randy Payne, founder of
FixMyMerch&trade;.</p>
<p>Randy Payne is a husband, father, and football coach from Fort
Collins, Colorado. His story — from federal prison to Friday night
lights — is a testimony of God's power to restore broken things. He is
head coach of the Fort Collins Outlaws and the author of
<b><i>Know Your Job, Do Your Job</i></b>: faith, family, football, and
purpose — every day, every rep, every time.</p>
<h2>The book</h2>
<p><b><i>Know Your Job, Do Your Job</i></b> — published July 28, 2026
via Kindle Direct Publishing (KDP). Available on Amazon in paperback
($12.88), eBook ($9.99), and hardcover ($24.99).</p>
<p><a class="btn" href="https://a.co/d/0efoJU7u" target="_blank"
rel="noopener">Buy the book on Amazon</a></p>
<p>More about the author:
<a href="https://www.amazon.com/stores/Randy-Payne/author/B0HCN6RZX2"
target="_blank" rel="noopener">Amazon author page</a> &middot;
<a href="https://www.goodreads.com/author/show/71444634.Randy_Payne"
target="_blank" rel="noopener">Goodreads author page</a></p>
<h2>Contact the author</h2>
<p>Official author email:
<a href="mailto:triple7hooker@gmail.com">triple7hooker@gmail.com</a></p>
<p class="muted small">This is Randy Payne's own website — he owns and
operates FixMyMerch&trade; (fixmymerch.com).</p>
</div>
"""
    return (PAGE_HEAD.format(title="Randy Payne — Author", css=CSS) + body + PAGE_FOOT).encode("utf-8")


def landing_page(error: str = "") -> bytes:
    err = f'<div class="err"><b>That didn\'t go through:</b> {html.escape(error)}</div>' if error else ""
    body = f"""
<div class="card">
<h1>Your catalog has problems you can't see. We find them.</h1>
<p>Somewhere in your catalog there's a design with too many tags, a file
you uploaded twice, and artwork that gets its edges chopped off on phone
cases. Most sellers only find out when a listing gets pulled or a buyer
complains. FixMyMerch&trade; checks your own design files and tells you,
in plain language, exactly what's broken and how to fix it.</p>
<div class="steps">
<div class="step"><b>1. Upload</b><br>Your design images (or one .zip of
them), plus a listing file with titles &amp; tags if you have one.</div>
<div class="step"><b>2. We check</b><br>Tag rules, duplicates, color
variants, and how your artwork's shape fits real product print areas.</div>
<div class="step"><b>3. You fix</b><br>A plain-language report: what's
wrong, why it matters, and the exact fix list. Yours to download.</div>
</div>
</div>

<div class="card">
<h2>What it checks</h2>
<ul class="checks">
<li><b>Exact duplicates vs. color variants.</b> The same design uploaded
twice can get a listing pulled. The same artwork in different colors is
usually fine. We tell you which is which, design by design.</li>
<li><b>Tag rules for every platform you sell on.</b> Redbubble caps you
at 15 tags. TeePublic tag boxes hold 100 characters per tag. And if you
sell on Etsy: 13 tags max, 20 characters each — we flag that too.</li>
<li><b>Artwork fit.</b> Wide artwork on a tall product (like a phone
case) and tall artwork on a wide product (like a mug) gets cropped. We
flag the mismatches before your buyers see them.</li>
<li><b>Missing and extra files.</b> Listing entries with no design file
behind them, and design files that never made it into a listing.</li>
</ul>
</div>

<div class="card">
<h2>From a seller who's been there</h2>
<p><b>TeePublic account stuck on &ldquo;Pending&rdquo;?</b> For most
sellers the review never started — one piece of the store profile is
missing, and it's usually the banner. We know, because it happened to
us. <a href="/teepublic-account-pending">Read why it happens and what
to do</a>.</p>
</div>

<div class="card">
<h2>Run your catalog health check <span class="free">FREE</span></h2>
<p><b>Free catalog health check for the first 10 sellers</b> — full
report, no card, no catch. After that, checks are part of the
$14.99/month subscription below.</p>
{err}
<form method="post" action="/check" enctype="multipart/form-data">
<label for="email">Your email</label>
<input type="email" id="email" name="email" required
placeholder="you@example.com">
<label for="shop">Shop name <span class="muted">(optional — shown on your report)</span></label>
<input type="text" id="shop" name="shop" maxlength="80" placeholder="My POD shop">
<label for="designs">Design images — select files, or one .zip of them</label>
<input type="file" id="designs" name="designs" multiple required
accept=".png,.jpg,.jpeg,.webp,.zip">
<label for="listing">Listing file <span class="muted">(optional — .csv or .md with name / title / tags)</span></label>
<input type="file" id="listing" name="listing" accept=".csv,.md">
<button class="go" type="submit">Check my catalog</button>
<p class="muted small">Up to {MAX_IMAGES} designs per check. Checking a big
catalog can take a few minutes — please leave this page open.</p>
</form>
</div>

<div class="card">
<h2>Your files stay yours</h2>
<p>Your uploaded files are <b>deleted as soon as your check finishes</b> —
only your report is kept, and only for a short time so you can download
it. FixMyMerch&trade; <b>never asks for your store password</b> and never
logs into your store. Everything runs from the files you choose to
upload, the same files you send to your stores.</p>
</div>
""" + SUBSCRIBE_CARD
    return (PAGE_HEAD.format(title="Catalog Health Check", css=CSS) + body + PAGE_FOOT).encode("utf-8")


# ------------------------------------------------------- markdown -> html
def md_to_html(md: str) -> str:
    """Tiny converter for the checker's predictable report format."""
    out, in_list = [], False

    def inline(t: str) -> str:
        t = html.escape(t)
        return re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t)

    for raw in md.splitlines():
        line = raw.rstrip()
        if line.startswith("- "):
            if not in_list:
                out.append("<ul>"); in_list = True
            out.append(f"<li>{inline(line[2:])}</li>")
            continue
        if in_list:
            out.append("</ul>"); in_list = False
        if not line.strip():
            continue
        if line.startswith("### "):
            out.append(f"<h3>{inline(line[4:])}</h3>")
        elif line.startswith("## "):
            out.append(f"<h2>{inline(line[3:])}</h2>")
        elif line.startswith("# "):
            out.append(f"<h1>{inline(line[2:])}</h1>")
        elif line.strip() == "---":
            out.append("<hr>")
        else:
            out.append(f"<p>{inline(line)}</p>")
    if in_list:
        out.append("</ul>")
    return "\n".join(out)


# ------------------------------------------------------------- multipart
def parse_multipart(body: bytes, content_type: str):
    """Return (fields: dict[str,str], files: list[(field, filename, bytes)])."""
    m = re.search(r"boundary=(?:\"([^\"]+)\"|([^;]+))", content_type)
    if not m:
        raise ValueError("missing multipart boundary")
    boundary = (m.group(1) or m.group(2)).strip().encode()
    fields, files = {}, []
    for part in body.split(b"--" + boundary):
        part = part.strip(b"\r\n")
        if not part or part == b"--":
            continue
        if part.endswith(b"--"):
            part = part[:-2].rstrip(b"\r\n")
        head, sep, data = part.partition(b"\r\n\r\n")
        if not sep:
            continue
        headers = {}
        for ln in head.decode("utf-8", "replace").split("\r\n"):
            if ":" in ln:
                k, v = ln.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        disp = headers.get("content-disposition", "")
        name_m = re.search(r'name="([^"]*)"', disp)
        if not name_m:
            continue
        name = name_m.group(1)
        file_m = re.search(r'filename="([^"]*)"', disp)
        if file_m is not None:
            files.append((name, file_m.group(1), data))
        else:
            fields[name] = data.decode("utf-8", "replace").strip()
    return fields, files


def safe_name(filename: str) -> str:
    base = os.path.basename(filename.replace("\\", "/"))
    base = re.sub(r"[^A-Za-z0-9._-]+", "_", base).strip("._")
    return base or "file"


# ----------------------------------------------------------------- jobs
def sweep_old_jobs():
    if not JOBS_DIR.exists():
        return
    now = time.time()
    for child in JOBS_DIR.iterdir():
        try:
            if child.is_dir() and now - child.stat().st_mtime > JOB_TTL_SECONDS:
                shutil.rmtree(child, ignore_errors=True)
        except OSError:
            pass


def save_designs(job_dir: Path, files) -> tuple[int, list[str]]:
    """Save accepted design images (direct or from zips). Returns
    (count, problems). Uploaded bytes are written to disk; image files
    are never executed — the checker only opens them with Pillow."""
    img_dir = job_dir / "images"
    img_dir.mkdir(parents=True, exist_ok=True)
    saved, problems, unpacked_total = {}, [], 0

    def store(name: str, data: bytes):
        if len(data) > MAX_FILE_BYTES:
            problems.append(f"{name}: file is too large (max {MAX_FILE_BYTES // (1024*1024)} MB per file).")
            return
        stem, ext = os.path.splitext(name)
        candidate, n = name, 2
        while candidate in saved:
            candidate = f"{stem}_{n}{ext}"
            n += 1
        (img_dir / candidate).write_bytes(data)
        saved[candidate] = True

    for field, filename, data in files:
        if field != "designs" or not filename:
            continue
        name = safe_name(filename)
        ext = os.path.splitext(name)[1].lower()
        if ext == ".zip":
            if len(data) > MAX_ZIP_BYTES:
                problems.append(f"{name}: zip is too large.")
                continue
            try:
                zf = zipfile.ZipFile(io.BytesIO(data))
            except zipfile.BadZipFile:
                problems.append(f"{name}: could not be read as a .zip file.")
                continue
            for info in zf.infolist():
                if info.is_dir():
                    continue
                member = safe_name(info.filename)  # flatten: kills zip-slip
                mext = os.path.splitext(member)[1].lower()
                if mext not in IMG_EXTS:
                    continue
                if info.file_size > MAX_FILE_BYTES:
                    problems.append(f"{member} (in zip): too large, skipped.")
                    continue
                unpacked_total += info.file_size
                if unpacked_total > MAX_ZIP_UNPACKED:
                    problems.append("Zip contents exceed the total size limit; remaining files skipped.")
                    break
                store(member, zf.read(info))
        elif ext in IMG_EXTS:
            store(name, data)
        else:
            problems.append(f"{name}: file type not accepted (images or .zip only).")
    return len(saved), problems


def run_check(job_dir: Path, email: str, shop: str, listing_path: Path | None) -> Path:
    out = job_dir / "report.md"
    cmd = [sys.executable, str(CHECKER), "--images", str(job_dir / "images"),
           "--out", str(out), "--shop", shop or "Your catalog"]
    if listing_path is not None:
        cmd += ["--listing", str(listing_path)]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=CHECK_TIMEOUT)
    if proc.returncode != 0 or not out.exists():
        raise RuntimeError("checker failed: " + (proc.stderr.strip()[-500:] or proc.stdout.strip()[-500:]))
    (job_dir / "meta.json").write_text(json.dumps(
        {"email": email, "shop": shop, "created": time.time()}), encoding="utf-8")
    return out


# -------------------------------------------------------------- handler
class Handler(BaseHTTPRequestHandler):
    server_version = "FixMyMerch/1.0"

    def log_message(self, fmt, *args):  # keep the console readable
        sys.stderr.write("%s - %s\n" % (self.address_string(), fmt % args))

    def _send(self, code, body: bytes, ctype="text/html; charset=utf-8", extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _error_page(self, msg: str):
        self._send(400, landing_page(msg))

    def do_GET(self):
        sweep_old_jobs()
        if self.path in ("/", "/index.html"):
            self._send(200, landing_page())
            return
        if self.path in ("/teepublic-account-pending", "/teepublic-account-pending/"):
            self._send(200, teepublic_pending_page())
            return
        if self.path in ("/author", "/author/"):
            self._send(200, author_page())
            return
        if self.path in ("/logo.png", "/favicon.ico") and LOGO_FILE.exists():
            self._send(200, LOGO_FILE.read_bytes(), "image/png",
                       {"Cache-Control": "public, max-age=86400"})
            return
        m = re.fullmatch(r"/report/([0-9a-f]{32})\.md", self.path)
        if m:
            path = JOBS_DIR / m.group(1) / "report.md"
            if path.exists():
                self._send(200, path.read_bytes(), "text/markdown; charset=utf-8",
                           {"Content-Disposition": 'attachment; filename="fixmymerch-health-check.md"'})
                return
        self._send(404, (PAGE_HEAD.format(title="Not found", css=CSS)
                         + '<div class="card"><h1>Not found</h1><p>That page is not here. '
                         + '<a href="/">Back to the health check</a>.</p></div>'
                         + PAGE_FOOT).encode("utf-8"))

    def do_POST(self):
        if self.path != "/check":
            self._send(404, b"not found", "text/plain")
            return
        sweep_old_jobs()
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            length = 0
        if length <= 0 or length > MAX_BODY_BYTES:
            self._error_page(f"upload is empty or too large (max {MAX_BODY_BYTES // (1024*1024)} MB total).")
            return
        body = self.rfile.read(length)
        try:
            fields, files = parse_multipart(body, self.headers.get("Content-Type", ""))
        except ValueError as e:
            self._error_page(str(e))
            return

        email = fields.get("email", "")
        if not EMAIL_RE.match(email):
            self._error_page("please enter a valid email address.")
            return
        shop = fields.get("shop", "")[:80]

        job_id = uuid.uuid4().hex
        job_dir = JOBS_DIR / job_id
        job_dir.mkdir(parents=True, exist_ok=True)
        try:
            count, problems = save_designs(job_dir, files)
            if count == 0:
                shutil.rmtree(job_dir, ignore_errors=True)
                detail = (" Details: " + " ".join(problems)) if problems else ""
                self._error_page("no design images were found in that upload. "
                                 "Please send .png/.jpg files, or a .zip of them." + detail)
                return
            if count > MAX_IMAGES:
                shutil.rmtree(job_dir, ignore_errors=True)
                self._error_page(f"that is {count} designs — the limit per check is {MAX_IMAGES}. "
                                 "Please split the catalog into smaller batches.")
                return
            listing_path = None
            for field, filename, data in files:
                if field != "listing" or not filename:
                    continue
                name = safe_name(filename)
                if os.path.splitext(name)[1].lower() in LISTING_EXTS and len(data) <= MAX_FILE_BYTES:
                    listing_path = job_dir / name
                    listing_path.write_bytes(data)
                else:
                    problems.append(f"{name}: listing file must be a .csv or .md file.")
            report_path = run_check(job_dir, email, shop, listing_path)
        except subprocess.TimeoutExpired:
            shutil.rmtree(job_dir, ignore_errors=True)
            self._error_page("the check took too long and was stopped. "
                             "Try fewer designs per upload.")
            return
        except Exception as e:  # show the problem plainly
            shutil.rmtree(job_dir, ignore_errors=True)
            self._error_page(f"something went wrong while checking: {e}")
            return
        finally:
            # Uploaded images are deleted as soon as processing ends —
            # only the report (and job meta) stay, until the TTL sweep.
            img_dir = job_dir / "images"
            if img_dir.exists():
                shutil.rmtree(img_dir, ignore_errors=True)

        report_html = md_to_html(report_path.read_text(encoding="utf-8"))
        notes = ""
        if problems:
            items = "".join(f"<li>{html.escape(p)}</li>" for p in problems)
            notes = f'<div class="card"><h2>Upload notes</h2><ul>{items}</ul></div>'
        body_html = f"""
<div class="card"><h1>Your catalog health report is ready</h1>
<p>Report for <b>{html.escape(email)}</b>{(' — ' + html.escape(shop)) if shop else ''}.
Checked {count} design file(s). Your uploaded images have been deleted from
the server; only this report is kept, and only for a short time.</p>
<p><a class="btn" href="/report/{job_id}.md">Download the report (.md)</a>
&nbsp; <a href="/">Run another check</a></p></div>
{notes}
<div class="card report">{report_html}</div>
""" + SUBSCRIBE_CARD
        self._send(200, (PAGE_HEAD.format(title="Your Health Report", css=CSS)
                         + body_html + PAGE_FOOT).encode("utf-8"))


def main():
    ap = argparse.ArgumentParser(description="FixMyMerch website")
    ap.add_argument("--host", default=None,
                    help="default: $HOST, or 0.0.0.0 when $PORT is set, else 127.0.0.1")
    ap.add_argument("--port", type=int, default=None,
                    help="default: $PORT, else 8765")
    args = ap.parse_args()
    host = args.host or os.environ.get("HOST") or (
        "0.0.0.0" if os.environ.get("PORT") else "127.0.0.1")
    port = args.port or int(os.environ.get("PORT", "8765"))
    if not CHECKER.exists():
        sys.exit(f"checker script not found: {CHECKER}")
    JOBS_DIR.mkdir(parents=True, exist_ok=True)
    srv = ThreadingHTTPServer((host, port), Handler)
    print(f"FixMyMerch on http://{host}:{port}  (checker: {CHECKER})")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
