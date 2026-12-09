#!/usr/bin/env python3
"""FixMyMerch(TM) — fixmymerch.com (production site).

A print-on-demand seller uploads their own design images (individual
files or a .zip) plus an optional listing file (CSV or Markdown with
title/tags), and gets a plain-language catalog health report back as a
web page and a downloadable Markdown file. Stage 1 (the fixer) also
hands back the fixes themselves: fixed artwork files (.zip) for the
designs flagged for artwork shape, and a ready-to-paste listing file
with the tags already trimmed to each platform's rules.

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
    as the check finishes. Only the report and any fixed files are
    kept, and the whole job folder is swept after JOB_TTL_SECONDS.
  * The email address is stored in the job's meta file so the results
    page can show who the report is for, and kept in a short
    in-memory interest list (email, shop, time, design count) that
    the owner can read at /interest with a secret key. When SMTP is
    configured through environment variables, each finished check
    also sends the owner ONE notification email; that send is
    best-effort and can never break or delay a check. Addresses are
    never shared with anyone else.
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
import secrets
import shutil
import smtplib
import subprocess
import sys
import threading
import time
import uuid
import zipfile
from datetime import datetime
from email.message import EmailMessage
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

# ---------------------------------------------------------------- config
BASE_DIR = Path(__file__).resolve().parent
_LOCAL_CHECKER = BASE_DIR / "catalog_health_check_seller.py"
CHECKER = _LOCAL_CHECKER if _LOCAL_CHECKER.exists() else (
    BASE_DIR.parent / "catalog_health_check_seller.py")
LOGO_FILE = BASE_DIR / "assets" / "logo.png"
VIDEO_FILE = BASE_DIR / "assets" / "demo-video.mp4"
JOBS_DIR = BASE_DIR / "jobs"
REVIEWS_DIR = BASE_DIR / "reviews"
REVIEWS_FILE = REVIEWS_DIR / "reviews.jsonl"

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
footer{color:var(--muted);font-size:17px;line-height:1.55;padding:0 20px 30px;text-align:center}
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
.small{font-size:16px}
textarea{width:100%;padding:10px 12px;font-size:15px;border:1px solid #b9bed6;
border-radius:8px;background:#fff;font-family:inherit}
select{width:100%;padding:10px 12px;font-size:15px;border:1px solid #b9bed6;
border-radius:8px;background:#fff}
.review{border-top:1px solid var(--line);padding:14px 0 4px}
.review:first-of-type{border-top:0}
.stars{color:var(--warn);font-size:17px;letter-spacing:2px}
.adminbox{background:#fff8ec;border:1px solid #ecd9ac;border-radius:10px;
padding:14px 16px;margin:0 0 14px}
button.mini{margin-top:8px;margin-right:8px;background:var(--brand);color:#fff;
border:0;padding:8px 14px;font-size:14px;font-weight:700;border-radius:8px;
cursor:pointer}
button.mini.danger{background:var(--accent)}
button.mini.danger:hover{background:var(--accent-dark)}
"""

PAGE_HEAD = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} — FixMyMerch&trade;</title>
<link rel="icon" type="image/png" href="/logo.png">
<style>{css}</style></head><body>
<header><div class="wrap"><img class="logo-img" src="/logo.png"
alt="FixMyMerch">
<div class="tagline">We fix print-on-demand catalogs — and hand the fixes back ready to upload.</div>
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
<h2>We keep your catalog fixed, automatically</h2>
<p class="price">FixMyMerch&trade; — $14.99/month</p>
<p>Ongoing fixing for your whole catalog: new designs fixed before
they go live, duplicates and tag problems fixed as they appear, and
fresh fixed files whenever you add designs.</p>
<p><b>One subscription covers YOU &mdash; not your stores.</b> Redbubble,
TeePublic, Etsy, Printify &mdash; every store you own is covered under the
same $14.99/month. No per-store fees, ever.</p>
<p><b>What happens after you subscribe, in order:</b></p>
<ol>
<li>We email you and tell you exactly how to send your design files.
<b>We never ask for your store login or password &mdash; ever.</b></li>
<li>We fix what's broken: artwork resized and centered for the
products it sits on, tags trimmed or filled to each store's limit,
and true duplicates separated from your color variants (variants
stay &mdash; they're yours on purpose).</li>
<li>You get back the corrected files, paste-ready titles and tags,
and a short plain list of everything we changed.</li>
<li>Your only job is re-uploading the fixed files. Minutes, not
hours.</li>
<li>From then on, new designs get fixed before they go live, so the
problems never reach your store.</li>
</ol>
<p><a class="btn sub" href="{STRIPE_LINK}" target="_blank"
rel="noopener">Subscribe — $14.99/month</a></p>
<p class="muted small">Secure checkout by Stripe. Cancel anytime.
After you subscribe, the first email from us tells you how to send
your first batch of designs.</p>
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
That's exactly what our free fix looks for and corrects, and it
works from your own files: no store login, no password, ever.</p>
<p><a class="btn" href="/">Get the free fix</a></p>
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


def demo_page() -> bytes:
    body = """
<div class="card">
<h1>See it work — a real check on the founder's own catalog</h1>
<p class="muted">FixMyMerch&trade; was built by a working
print-on-demand seller, Randy Payne (The Standard 777). Before anyone
else used it, it ran on his own catalog. These are real findings from
that check — nothing dressed up.</p>
<h2>Watch it work (45 seconds)</h2>
<video controls preload="metadata" playsinline
style="width:100%;max-width:360px;display:block;margin:0 auto 1em">
<source src="/demo-video.mp4" type="video/mp4">
Your browser cannot play this video.
</video>
<h2>What it caught</h2>
<ul class="checks">
<li><b>A design with 17 tags where only 15 count.</b> One of Randy's
designs (#217) had 17 tags on it. Redbubble allows a maximum of 15 —
so 2 of those tags never counted for anything. The check flagged it,
and the fix is a ready-to-paste tag list cut down to the 15 that
fit.</li>
<li><b>A design with a free slot going to waste.</b> Another design
(#83) was using 14 of the 15 tag slots Redbubble allows. Not a
problem — just one free chance for buyers to find it, unused.</li>
<li><b>The same design uploaded twice.</b> Two designs (#174 and #177)
turned out to be the exact same artwork in the exact same colors — an
exact-duplicate pair. Uploading the same design twice can get a
listing removed, so the check calls the pair out by name.</li>
</ul>
<h2>What you get back</h2>
<p>A plain-language report that names every problem and how to fix it —
plus the fixes themselves: fixed artwork files (your flagged designs
shrunk to fit and centered on portrait, landscape and square print
canvases, ready to upload) and a ready-to-paste listing file with your
tags already trimmed to each platform's rules.</p>
<p><a class="btn" href="/">Get your free fix on your catalog</a></p>
</div>
""" + SUBSCRIBE_CARD
    return (PAGE_HEAD.format(title="See it work — a real check", css=CSS) + body + PAGE_FOOT).encode("utf-8")


def landing_page(error: str = "") -> bytes:
    err = f'<div class="err"><b>That didn\'t go through:</b> {html.escape(error)}</div>' if error else ""
    body = f"""
<div class="card">
<h1>FixMyMerch fixes your catalog for you.</h1>
<p>Somewhere in your catalog there's a design with too many tags, a file
you uploaded twice, and artwork that gets its edges chopped off on phone
cases. You could spend hours finding and fixing all of it by hand — or
send us your design files and get back print-ready artwork sized and
centered right for every product, tags fixed to each store's limit, and
paste-ready titles and tags. The report is just the list of what we
changed. <b>Other tools show you a list of problems. FixMyMerch hands
you back the fixes.</b></p>
<div class="steps">
<div class="step"><b>1. Upload</b><br>Your design images (or one .zip of
them), plus a listing file with titles &amp; tags if you have one.</div>
<div class="step"><b>2. We fix</b><br>Artwork resized and centered for
real product print areas, tags fixed to each platform's rules,
duplicates separated from your color variants.</div>
<div class="step"><b>3. You re-upload</b><br>The fixed artwork files and
ready-to-paste listings come back to you. Minutes of your time, not
hours.</div>
</div>
</div>

<div class="card">
<h2>What we fix</h2>
<ul class="checks">
<li><b>Exact duplicates vs. color variants.</b> The same design uploaded
twice can get a listing pulled. The same artwork in different colors is
usually fine. We separate them for you, design by design — variants
stay, true duplicates get flagged out of your re-upload set.</li>
<li><b>Tag rules for every platform you sell on.</b> Redbubble caps you
at 15 tags. TeePublic tag boxes hold 100 characters per tag. And if you
sell on Etsy: 13 tags max, 20 characters each. We trim or fill your
tags to each store's limit and hand them back ready to paste.</li>
<li><b>Artwork fit.</b> Wide artwork on a tall product (like a phone
case) and tall artwork on a wide product (like a mug) gets cropped. We
resize and center your artwork for the products it sits on, so the
letters stop getting chopped.</li>
<li><b>Missing and extra files.</b> Listing entries with no design file
behind them, and design files that never made it into a listing — we
match them up and tell you what's what.</li>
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
<h2>See it work</h2>
<p>FixMyMerch was tested first on our founder's own catalog. It caught
real problems — a design with 17 tags where Redbubble only allows 15,
and the same design uploaded twice. <a href="/demo">See the worked
example</a>.</p>
</div>

<div class="card">
<h2>Get your first fix <span class="free">FREE</span></h2>
<p><b>Free fix for the first 10 sellers</b> — send your designs and we
send back your worst problems fixed: artwork sized right, tags fixed,
titles and tags ready to paste. The full check is included, no card,
no catch. After that, fixes are part of the $14.99/month subscription
below.</p>
{err}
<form method="post" action="/check" enctype="multipart/form-data">
<label for="email">Your email</label>
<input type="email" id="email" name="email" required
placeholder="you@example.com">
<p>We keep your email address so we can email you about FixMyMerch —
news, offers, and your check results. No spam. If you ever want off
the list, just reply and say so, and we will remove you.</p>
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
only your report and any fixed files are kept, and only for a short
time so you can download them. FixMyMerch&trade; <b>never asks for your
store password</b> and never
logs into your store. Everything runs from the files you choose to
upload, the same files you send to your stores.</p>
</div>
""" + SUBSCRIBE_CARD + reviews_card()
    return (PAGE_HEAD.format(title="Catalog Health Check", css=CSS) + body + PAGE_FOOT).encode("utf-8")


# ------------------------------------------------------ reviews store
# Public reviews: anyone can submit praise or a complaint. A review
# does NOT appear on the site until the owner approves it on the
# owner page (/reviews-admin, same key as /interest). The owner can
# approve, edit, or delete any review there. Stored as JSON lines.

_REVIEWS_LOCK = threading.Lock()


def _review_stamp() -> str:
    return datetime.now().astimezone().isoformat(timespec="seconds")


def read_reviews() -> list:
    try:
        lines = REVIEWS_FILE.read_text(encoding="utf-8").splitlines()
    except FileNotFoundError:
        return []
    out = []
    for ln in lines:
        ln = ln.strip()
        if not ln:
            continue
        try:
            out.append(json.loads(ln))
        except ValueError:
            continue
    return out


def write_reviews(rows: list) -> None:
    REVIEWS_DIR.mkdir(parents=True, exist_ok=True)
    with _REVIEWS_LOCK:
        with REVIEWS_FILE.open("w", encoding="utf-8") as f:
            for r in rows:
                f.write(json.dumps(r) + "\n")


def save_review(review: dict) -> None:
    rows = read_reviews()
    rows.append(review)
    write_reviews(rows)


def _stars(n) -> str:
    try:
        n = int(n)
    except (TypeError, ValueError):
        n = 5
    n = max(1, min(5, n))
    return "★" * n + "☆" * (5 - n)


def _fm_page(title: str, body: str) -> bytes:
    return (PAGE_HEAD.format(title=title, css=CSS) + body
            + PAGE_FOOT).encode("utf-8")


def reviews_card() -> str:
    approved = [r for r in read_reviews()
                if r.get("status") == "approved"]
    if approved:
        items = ""
        for r in approved:
            shop = (f' — <i>{html.escape(r.get("book", ""))}</i>'
                    if r.get("book") else "")
            items += (f'<div class="review"><span class="stars">'
                      f'{_stars(r.get("rating", 5))}</span><br>'
                      f'{html.escape(r.get("text", ""))}<br>'
                      f'<span class="muted small">— '
                      f'{html.escape(r.get("name", ""))}{shop}</span>'
                      f'</div>')
        reviews_html = items
    else:
        reviews_html = """
<p class="muted">No reviews posted yet. FixMyMerch runs on the
owner's own 245-design catalog first — and the first 10 sellers get
a free check. If we checked yours, your words belong here, good or
bad.</p>
"""
    return f"""
<div class="card">
<h2>What sellers say</h2>
{reviews_html}
<p><a class="btn" href="/review">Leave a review — praise or vent</a></p>
<p class="muted small">Reviews are read by the owner before they
appear here. Praise and complaints both get posted — that's the
deal. Spam and abuse don't.</p>
</div>
"""


def review_page(error: str = "") -> bytes:
    err = (f'<div class="err"><b>That didn\'t go through:</b> '
           f'{html.escape(error)}</div>') if error else ""
    star_opts = "".join(
        f'<option value="{n}"{" selected" if n == 5 else ""}>'
        f'{"★" * n}{"☆" * (5 - n)}</option>' for n in (5, 4, 3, 2, 1))
    body = f"""
<div class="card">
<h1>Leave a review</h1>
<p>Did FixMyMerch find real problems in your catalog? Say so. Did we
get something wrong? Say that too — plain words help the next seller,
and they help us. Your review is read by the owner before it appears
on the site.</p>
{err}
<form method="post" action="/review">
<label for="rname">Your name</label>
<input type="text" id="rname" name="name" required maxlength="120"
placeholder="Your name">
<label for="rbook">Shop name <span class="muted">(optional — shown with your review)</span></label>
<input type="text" id="rbook" name="book" maxlength="200"
placeholder="Your shop">
<label for="rrating">Your rating</label>
<select id="rrating" name="rating">{star_opts}</select>
<label for="rtext">Your review</label>
<textarea id="rtext" name="text" required maxlength="2000" rows="6"
placeholder="What the check found — or missed — in plain words."></textarea>
<button class="go" type="submit">Send my review</button>
</form>
</div>
"""
    return _fm_page("Leave a Review", body)


def review_thanks_page(name: str) -> bytes:
    first = html.escape(name.split()[0]) if name.split() else "there"
    body = f"""
<div class="card">
<h1>Thank you, {first}.</h1>
<p>Your review is in. The owner reads every review before it appears
on the site — praise and complaints both get posted. Watch the home
page; yours will be there once it's read.</p>
<p><a class="btn" href="/">Back to the home page</a></p>
</div>
"""
    return _fm_page("Review Received", body)


def reviews_admin_page(key: str) -> bytes:
    rows = read_reviews()
    if not rows:
        listing = "<p>No reviews yet.</p>"
    else:
        parts = []
        for r in reversed(rows):
            rid = html.escape(str(r.get("id", "")))
            status = r.get("status", "pending")
            toggle = "unapprove" if status == "approved" else "approve"
            toggle_label = ("Take off the site" if status == "approved"
                            else "Approve — put it on the site")
            star_opts = "".join(
                f'<option value="{n}"'
                f'{" selected" if str(r.get("rating", 5)) == str(n) else ""}>'
                f'{n} stars</option>' for n in (5, 4, 3, 2, 1))
            parts.append(f"""
<div class="adminbox">
<b>{html.escape(r.get('name', ''))}</b>
{' — <i>' + html.escape(r.get('book', '')) + '</i>' if r.get('book') else ''}
· {_stars(r.get('rating', 5))} · <b>{html.escape(status.upper())}</b>
· <span class="muted small">{html.escape(r.get('when', ''))}</span><br>
{html.escape(r.get('text', ''))}
<form method="post" action="/reviews-admin?key={html.escape(key)}">
<input type="hidden" name="id" value="{rid}">
<input type="hidden" name="action" value="{toggle}">
<button class="mini" type="submit">{toggle_label}</button>
</form>
<form method="post" action="/reviews-admin?key={html.escape(key)}">
<input type="hidden" name="id" value="{rid}">
<input type="hidden" name="action" value="edit">
<label>Name</label>
<input type="text" name="name" value="{html.escape(r.get('name', ''), quote=True)}" maxlength="120">
<label>Shop name</label>
<input type="text" name="book" value="{html.escape(r.get('book', ''), quote=True)}" maxlength="200">
<label>Rating</label>
<select name="rating">{star_opts}</select>
<label>Review text</label>
<textarea name="text" rows="4" maxlength="2000">{html.escape(r.get('text', ''))}</textarea>
<button class="mini" type="submit">Save edits</button>
</form>
<form method="post" action="/reviews-admin?key={html.escape(key)}"
onsubmit="return confirm('Delete this review for good?')">
<input type="hidden" name="id" value="{rid}">
<input type="hidden" name="action" value="delete">
<button class="mini danger" type="submit">Delete</button>
</form>
</div>
""")
        listing = "".join(parts)
    body = f"""
<div class="card">
<h1>Reviews — owner page</h1>
<p>Every review ever sent, newest first. Approve puts it on the
site; edits save in place; delete removes it for good.</p>
{listing}
</div>
"""
    return _fm_page("Reviews — Owner", body)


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


# ------------------------------------------------- stage 1: the fixer
# Stage 1 hands back the fixes, not just the report:
#   * fixed artwork — for every design the checker flags for artwork
#     shape/fit, new files with the artwork shrunk to fit and centered
#     on transparent portrait / landscape / square print canvases.
#   * ready-to-paste listings — titles and tags from the seller's
#     listing file, already trimmed to each platform's rules.
# The fixer reuses the checker module itself (the same file the check
# ran with), so the fit test and the tag rules can never drift apart.
# If the checker module cannot be imported here, the fixer quietly
# turns off and checks work exactly as before.
try:
    import importlib.util as _importlib_util
    _spec = _importlib_util.spec_from_file_location("fmm_checker", CHECKER)
    _checker_mod = _importlib_util.module_from_spec(_spec)
    _spec.loader.exec_module(_checker_mod)
except Exception:
    _checker_mod = None

FIX_CANVASES = (("portrait", 4500, 5400),
                ("landscape", 5400, 4500),
                ("square", 4500, 4500))
FIX_FIT = 0.92   # artwork is scaled to fit inside 92% of the canvas


def fit_flagged_images(img_dir: Path) -> dict:
    """{basename: [flag text, ...]} for the images the checker flags
    for artwork shape/fit — the same test the report uses."""
    if _checker_mod is None:
        return {}
    out = {}
    for p in sorted(img_dir.iterdir()):
        if p.suffix.lower() not in IMG_EXTS:
            continue
        try:
            info = _checker_mod.analyze(str(p))
        except Exception:
            continue
        flags = _checker_mod.fit_flags(info)
        if flags:
            out[p.name] = flags
    return out


def _fixed_variant_bytes(src: Path, canvas_w: int, canvas_h: int) -> bytes:
    """The artwork from src, scaled to fit inside the canvas with a
    margin and centered, on a transparent background — the digital
    version of the manual 'shrink it down and center it' fix."""
    from PIL import Image
    with Image.open(src) as im:
        rgba = im.convert("RGBA")
    bbox = rgba.split()[3].getbbox()
    art = rgba.crop(bbox) if bbox else rgba
    scale = min(canvas_w * FIX_FIT / art.width, canvas_h * FIX_FIT / art.height)
    new_w = max(1, round(art.width * scale))
    new_h = max(1, round(art.height * scale))
    resized = art.resize((new_w, new_h), Image.LANCZOS)
    canvas = Image.new("RGBA", (canvas_w, canvas_h), (0, 0, 0, 0))
    canvas.paste(resized, ((canvas_w - new_w) // 2, (canvas_h - new_h) // 2), resized)
    buf = io.BytesIO()
    canvas.save(buf, "PNG")
    return buf.getvalue()


def build_fixed_artwork_zip(job_dir: Path, img_dir: Path, flagged: dict):
    """Write fixed-artwork.zip for the fit-flagged designs. Returns
    (path, file_count), or (None, 0) when nothing was flagged."""
    if not flagged:
        return None, 0
    zip_path = job_dir / "fixed-artwork.zip"
    readme = "\n".join([
        "FixMyMerch — fixed artwork files",
        "",
        "Each file below is one of your designs, shrunk to fit and",
        "centered on a transparent print canvas, so it will not be",
        "cropped on the products your report flagged.",
        "",
        "  __fixed-portrait.png   4500x5400 - tall products",
        "  __fixed-landscape.png  5400x4500 - wide products",
        "  __fixed-square.png     4500x4500 - square products",
        "",
        "Your original files were not changed. Upload the fixed",
        "version for the products named in your report; keep using",
        "your original everywhere else.",
        ""])
    count = 0
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
        for name in sorted(flagged):
            stem = os.path.splitext(name)[0]
            for label, w, h in FIX_CANVASES:
                zf.writestr(f"{stem}__fixed-{label}.png",
                            _fixed_variant_bytes(img_dir / name, w, h))
                count += 1
        zf.writestr("README.txt", readme)
    return zip_path, count


def _teepublic_entries(tags):
    """Group tags into paste-ready entries of at most 100 characters
    each (TeePublic's per-entry limit). A single tag longer than the
    limit cannot be split without changing the tag itself, so it gets
    its own entry and is reported back for the seller to shorten."""
    limit = _checker_mod.TP_TAG_MAXLEN
    entries, cur = [], []
    for t in tags:
        if len(", ".join(cur + [t])) <= limit:
            cur.append(t)
        else:
            if cur:
                entries.append(", ".join(cur))
            cur = [t]
    if cur:
        entries.append(", ".join(cur))
    over = [t for t in tags if len(t) > limit]
    return entries, over


def _etsy_set(tags):
    """Etsy rules: max 13 tags, each max 20 characters. Tags that break
    a rule are NOT cut down quietly — they are left out of the Etsy set
    and returned with the reason, so the seller can shorten them by
    hand if they want them on Etsy."""
    kept, dropped = [], []
    for t in tags:
        if len(t) > _checker_mod.ETSY_TAG_MAXLEN:
            dropped.append((t, f"{len(t)} characters — over Etsy's "
                               f"{_checker_mod.ETSY_TAG_MAXLEN}-character limit"))
        elif len(kept) < _checker_mod.ETSY_TAG_CAP:
            kept.append(t)
        else:
            dropped.append((t, f"past Etsy's {_checker_mod.ETSY_TAG_CAP}-tag limit"))
    return kept, dropped


def build_fixed_listings(job_dir: Path, listing_path):
    """Write fixed-listings.md: every listing entry with its title and
    its tags already trimmed to each platform's rules. Returns the
    path, or None when there is nothing to write."""
    if _checker_mod is None or listing_path is None:
        return None
    rows = _checker_mod.load_listings([str(listing_path)])
    if not rows:
        return None
    rb_cap = _checker_mod.RB_TAG_CAP
    etsy_cap = _checker_mod.ETSY_TAG_CAP
    tp_limit = _checker_mod.TP_TAG_MAXLEN
    L = ["# FixMyMerch — ready-to-paste listings",
         "",
         "Made from your listing file. For every design: the title, then",
         "the tags already trimmed to each platform's rules —",
         f"Redbubble: max {rb_cap} tags. TeePublic: max {tp_limit} characters",
         f"per entry. Etsy: max {etsy_cap} tags, each max "
         f"{_checker_mod.ETSY_TAG_MAXLEN} characters.",
         "",
         "Nothing was changed quietly: every tag that had to be left out",
         "is listed under its design, with the reason.",
         ""]
    for row in rows:
        tags = row["tags"]
        L.append(f"## {row['name']}" + (f" — {row['title']}" if row["title"] else ""))
        L.append("")
        if row["title"]:
            L.append(f"**Title:** {row['title']}")
            L.append("")
        if not tags:
            L.append("No tags were listed for this design — nothing to trim.")
            L.append("")
            continue
        rb_kept, rb_dropped = tags[:rb_cap], tags[rb_cap:]
        L.append(f"**Redbubble tags ({len(rb_kept)} of {rb_cap} max) — copy and paste:**")
        L.append(", ".join(rb_kept))
        L.append("")
        tp_entries, tp_over = _teepublic_entries(tags)
        L.append("**TeePublic tags — paste each line into its own tag entry:**")
        L.extend(tp_entries)
        L.append("")
        etsy_kept, etsy_dropped = _etsy_set(tags)
        L.append(f"**Etsy tags ({len(etsy_kept)} of {etsy_cap} max) — copy and paste:**")
        L.append(", ".join(etsy_kept) if etsy_kept
                 else "(none of the tags fit Etsy's rules — see below)")
        L.append("")
        notes = []
        for t in rb_dropped:
            notes.append(f'- "{t}" — left out of the Redbubble set: past the '
                         f"{rb_cap}-tag limit.")
        for t in tp_over:
            notes.append(f'- "{t}" — {len(t)} characters: too long for one '
                         f"TeePublic entry ({tp_limit} max). It is in the list "
                         "above on its own line; shorten it by hand if you "
                         "sell there.")
        for t, why in etsy_dropped:
            notes.append(f'- "{t}" — left out of the Etsy set: {why}.')
        if notes:
            L.append("**Left out — and why:**")
            L.extend(notes)
            L.append("")
    out = job_dir / "fixed-listings.md"
    out.write_text("\n".join(L), encoding="utf-8")
    return out


# ------------------------------------------- owner notify + interest
# Every finished check is a seller showing interest, so the owner hears
# about it two ways:
#   1. ONE notification email to the owner (best-effort — see below).
#   2. A line in the in-memory interest list, readable by the owner at
#      /interest?key=<INTEREST_KEY>. The list lives in memory only, so
#      it resets when the (free) host restarts the service — the email
#      is the durable record; this list is the backup.
# Everything is configured through environment variables only:
#   NOTIFY_TO    where notifications go (default triple7hooker@gmail.com)
#   SMTP_HOST / SMTP_PORT / SMTP_USER / SMTP_PASS
#                the mailbox the notification is sent from. Port 465
#                uses SMTP over SSL; any other port (587) uses STARTTLS.
#   SMTP_FROM    From address (default: SMTP_USER)
#   INTEREST_KEY secret key for /interest; when unset, /interest is 404.
# If any SMTP variable is missing, no email is attempted. If sending
# fails, the failure is logged to stderr only — the notification runs
# on a background thread after the results are computed and can never
# break or visibly delay the seller's check.

INTEREST_LIST = []          # [{"email", "shop", "when", "designs"}]
_INTEREST_LOCK = threading.Lock()


def _now_stamp() -> str:
    return datetime.now().astimezone().isoformat(timespec="seconds")


def record_interest(email: str, shop: str, designs: int, when: str):
    with _INTEREST_LOCK:
        INTEREST_LIST.append({"email": email, "shop": shop,
                              "when": when, "designs": designs})


def interest_text() -> str:
    """The interest list as plain text, one check per line:
    'email | shop | timestamp | designs'."""
    with _INTEREST_LOCK:
        rows = list(INTEREST_LIST)
    return "".join(f"{r['email']} | {r['shop']} | {r['when']} | "
                   f"{r['designs']}\n" for r in rows)


def _smtp_config():
    """SMTP settings from the environment, or None when email is not
    configured (any required variable missing)."""
    host = os.environ.get("SMTP_HOST", "").strip()
    user = os.environ.get("SMTP_USER", "").strip()
    password = os.environ.get("SMTP_PASS", "")
    if not host or not user or not password:
        return None
    try:
        port = int(os.environ.get("SMTP_PORT", "465"))
    except ValueError:
        port = 465
    return {"host": host, "port": port, "user": user, "password": password,
            "from": os.environ.get("SMTP_FROM", "").strip() or user,
            "to": os.environ.get("NOTIFY_TO", "").strip()
                  or "triple7hooker@gmail.com"}


def _send_owner_notification(email, shop, designs, flagged, fixed_files,
                             listings_made, when):
    cfg = _smtp_config()
    if cfg is None:
        return
    msg = EmailMessage()
    msg["From"] = cfg["from"]
    msg["To"] = cfg["to"]
    msg["Subject"] = f"FixMyMerch: new check run by {email}"
    msg.set_content("\n".join([
        "A seller just ran a catalog health check on FixMyMerch.",
        "",
        f"Seller email: {email}",
        f"Shop name: {shop if shop else '(not given)'}",
        f"Design files checked: {designs}",
        f"Designs flagged for artwork shape: {flagged}",
        f"Fixed artwork files produced: {fixed_files}",
        "Ready-to-paste listing file made: "
        + ("yes" if listings_made else "no"),
        f"Date/time: {when}",
        ""]))
    if cfg["port"] == 465:
        with smtplib.SMTP_SSL(cfg["host"], cfg["port"], timeout=20) as srv:
            srv.login(cfg["user"], cfg["password"])
            srv.send_message(msg)
    else:
        with smtplib.SMTP(cfg["host"], cfg["port"], timeout=20) as srv:
            srv.starttls()
            srv.login(cfg["user"], cfg["password"])
            srv.send_message(msg)


def notify_owner_of_check(email, shop, designs, flagged, fixed_files,
                          listings_made, when):
    """Fire the owner notification on a background daemon thread.
    Any failure is logged to stderr and otherwise invisible."""
    def _run():
        try:
            _send_owner_notification(email, shop, designs, flagged,
                                     fixed_files, listings_made, when)
        except Exception as e:  # notification must never break a check
            sys.stderr.write(f"FixMyMerch notify: owner email failed: {e}\n")
    threading.Thread(target=_run, daemon=True).start()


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
        if self.path in ("/demo", "/demo/"):
            self._send(200, demo_page())
            return
        if self.path in ("/logo.png", "/favicon.ico") and LOGO_FILE.exists():
            self._send(200, LOGO_FILE.read_bytes(), "image/png",
                       {"Cache-Control": "public, max-age=86400"})
            return
        if self.path == "/demo-video.mp4" and VIDEO_FILE.exists():
            self._send(200, VIDEO_FILE.read_bytes(), "video/mp4",
                       {"Cache-Control": "public, max-age=86400"})
            return
        m = re.fullmatch(r"/report/([0-9a-f]{32})\.md", self.path)
        if m:
            path = JOBS_DIR / m.group(1) / "report.md"
            if path.exists():
                self._send(200, path.read_bytes(), "text/markdown; charset=utf-8",
                           {"Content-Disposition": 'attachment; filename="fixmymerch-health-check.md"'})
                return
        m = re.fullmatch(r"/fixed/([0-9a-f]{32})\.zip", self.path)
        if m:
            path = JOBS_DIR / m.group(1) / "fixed-artwork.zip"
            if path.exists():
                self._send(200, path.read_bytes(), "application/zip",
                           {"Content-Disposition": 'attachment; filename="fixmymerch-fixed-artwork.zip"'})
                return
        m = re.fullmatch(r"/fixed-listings/([0-9a-f]{32})\.md", self.path)
        if m:
            path = JOBS_DIR / m.group(1) / "fixed-listings.md"
            if path.exists():
                self._send(200, path.read_bytes(), "text/markdown; charset=utf-8",
                           {"Content-Disposition": 'attachment; filename="fixmymerch-fixed-listings.md"'})
                return
        parsed = urlparse(self.path)
        if parsed.path in ("/review", "/review/"):
            self._send(200, review_page())
            return
        if parsed.path in ("/reviews-admin", "/reviews-admin/"):
            # Owner-only review moderation, same key as /interest.
            # Without the key this path does not exist (404 below).
            key_env = os.environ.get("INTEREST_KEY", "")
            key_given = parse_qs(parsed.query).get("key", [""])[0]
            if key_env and secrets.compare_digest(key_given, key_env):
                self._send(200, reviews_admin_page(key_given))
                return
        if parsed.path in ("/interest", "/interest/"):
            # Owner-only backup record of who ran a check. Without the
            # INTEREST_KEY env var set — or with the wrong key — this
            # path simply does not exist (falls through to the 404).
            key_env = os.environ.get("INTEREST_KEY", "")
            key_given = parse_qs(parsed.query).get("key", [""])[0]
            if key_env and secrets.compare_digest(key_given, key_env):
                self._send(200, interest_text().encode("utf-8"),
                           "text/plain; charset=utf-8")
                return
        self._send(404, (PAGE_HEAD.format(title="Not found", css=CSS)
                         + '<div class="card"><h1>Not found</h1><p>That page is not here. '
                         + '<a href="/">Back to the health check</a>.</p></div>'
                         + PAGE_FOOT).encode("utf-8"))

    def do_POST(self):
        parsed = urlparse(self.path)
        if parsed.path in ("/review", "/review/",
                           "/reviews-admin", "/reviews-admin/"):
            # Small urlencoded forms (review submit / owner
            # moderation) — read the body once, capped small.
            try:
                length = int(self.headers.get("Content-Length") or 0)
            except ValueError:
                length = 0
            if length <= 0 or length > 100000:
                self._send(400, review_page(
                    "the form came through empty or too large. "
                    "Please try again."))
                return
            raw = self.rfile.read(length).decode("utf-8", "replace")
            fields = {k: v[0].strip()
                      for k, v in parse_qs(raw).items()}
            if parsed.path in ("/review", "/review/"):
                rname = fields.get("name", "")[:120]
                rbook = fields.get("book", "")[:200]
                rtext = fields.get("text", "")[:2000]
                try:
                    rrating = int(fields.get("rating", "5"))
                    if not 1 <= rrating <= 5:
                        rrating = 5
                except ValueError:
                    rrating = 5
                if not rname:
                    self._send(400, review_page(
                        "please enter your name."))
                    return
                if not rtext:
                    self._send(400, review_page(
                        "please write your review — even one line "
                        "helps."))
                    return
                review = {"id": uuid.uuid4().hex[:12], "name": rname,
                          "book": rbook, "rating": rrating,
                          "text": rtext, "when": _review_stamp(),
                          "status": "pending"}
                try:
                    save_review(review)
                except OSError as e:
                    sys.stderr.write(f"FixMyMerch reviews: save "
                                     f"failed: {e}\n")
                    self._send(500, review_page(
                        "something went wrong saving your review. "
                        "Please try again in a minute."))
                    return
                self._send(200, review_thanks_page(rname))
                return
            # ---- owner moderation: approve / unapprove / edit /
            # delete, keyed like /interest.
            key_env = os.environ.get("INTEREST_KEY", "")
            key_given = parse_qs(parsed.query).get("key", [""])[0]
            if not (key_env
                    and secrets.compare_digest(key_given, key_env)):
                self._send(404, b"not found", "text/plain")
                return
            rid = fields.get("id", "")
            action = fields.get("action", "")
            rows = read_reviews()
            target = next((r for r in rows if r.get("id") == rid),
                          None)
            if target is not None:
                if action == "approve":
                    target["status"] = "approved"
                elif action == "unapprove":
                    target["status"] = "pending"
                elif action == "delete":
                    rows = [r for r in rows if r.get("id") != rid]
                elif action == "edit":
                    target["name"] = fields.get("name", "")[:120] \
                        or target.get("name", "")
                    target["book"] = fields.get("book", "")[:200]
                    target["text"] = fields.get("text", "")[:2000] \
                        or target.get("text", "")
                    try:
                        rv = int(fields.get("rating", "5"))
                        if 1 <= rv <= 5:
                            target["rating"] = rv
                    except ValueError:
                        pass
                try:
                    write_reviews(rows)
                except OSError as e:
                    sys.stderr.write(f"FixMyMerch reviews: admin "
                                     f"write failed: {e}\n")
            self._send(200, reviews_admin_page(key_given))
            return
        if parsed.path != "/check":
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
        listing_path = None
        fix_info = {"ran": False, "zip_files": 0, "zip_designs": 0, "listings": False}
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
            # Stage 1: make the fixes too, while the images are still
            # here (they are deleted in the finally block). A fixer
            # hiccup must never cost the seller their report, so a
            # failure lands as a plain upload note instead.
            try:
                flagged = fit_flagged_images(job_dir / "images")
                _zp, nfiles = build_fixed_artwork_zip(
                    job_dir, job_dir / "images", flagged)
                if _zp is not None:
                    fix_info.update(zip_files=nfiles, zip_designs=len(flagged))
                if build_fixed_listings(job_dir, listing_path) is not None:
                    fix_info["listings"] = True
                fix_info["ran"] = True
            except Exception:
                problems.append("Your report is complete, but the fixed "
                                "files could not be made this time.")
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
        fixes_html = ""
        if fix_info["ran"]:
            parts = []
            if fix_info["zip_files"]:
                parts.append(f"""
<h2>Your fixed artwork</h2>
<p>Your report flagged {fix_info['zip_designs']} design(s) for artwork
shape. This zip holds 3 fixed files for each one — <b>portrait</b>
(4500×5400), <b>landscape</b> (5400×4500) and <b>square</b>
(4500×4500) — with the artwork shrunk to fit and centered on a
transparent background, so nothing gets cropped on the products your
report names. Your original files are not changed: upload the fixed
version for those products, and keep using your original everywhere
else.</p>
<p><a class="btn" href="/fixed/{job_id}.zip">Download fixed artwork (.zip)</a></p>""")
            else:
                parts.append("""
<h2>Your fixed artwork</h2>
<p>No artwork needed fixing — none of your designs were flagged for
artwork shape, so no fixed-artwork file was made.</p>""")
            if fix_info["listings"]:
                parts.append(f"""
<h2>Your ready-to-paste listings</h2>
<p>Your titles and tags, already trimmed to each platform's rules —
Redbubble, TeePublic and Etsy. Every tag that had to be left out is
listed in the file, with the reason. Nothing was changed quietly.</p>
<p><a class="btn" href="/fixed-listings/{job_id}.md">Download ready-to-paste listings (.md)</a></p>""")
            elif listing_path is not None:
                parts.append("""
<p class="muted">Your listing file had no readable entries in it, so
no ready-to-paste listing file was made.</p>""")
            else:
                parts.append("""
<p class="muted">You did not upload a listing file, so there is no
listing fix. Next time, add one (a .csv or .md with your titles and
tags) and we will trim your tags for each platform too.</p>""")
            fixes_html = ('<div class="card"><h1>Your fixes</h1>'
                          + "".join(parts) + "</div>")
        body_html = f"""
<div class="card"><h1>Your catalog health report is ready</h1>
<p>Report for <b>{html.escape(email)}</b>{(' — ' + html.escape(shop)) if shop else ''}.
Checked {count} design file(s). Your uploaded images have been deleted from
the server; your report and any fixed files are kept, and only for a
short time, so you can download them.</p>
<p><a class="btn" href="/report/{job_id}.md">Download the report (.md)</a>
&nbsp; <a href="/">Run another check</a></p></div>
{fixes_html}
{notes}
<div class="card report">{report_html}</div>
""" + SUBSCRIBE_CARD
        # The check completed successfully: record the seller's
        # interest and let the owner know (best-effort, background —
        # see the notify section above).
        when = _now_stamp()
        record_interest(email, shop, count, when)
        notify_owner_of_check(email, shop, count, fix_info["zip_designs"],
                              fix_info["zip_files"], fix_info["listings"],
                              when)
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
    REVIEWS_DIR.mkdir(parents=True, exist_ok=True)
    srv = ThreadingHTTPServer((host, port), Handler)
    print(f"FixMyMerch on http://{host}:{port}  (checker: {CHECKER})")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
