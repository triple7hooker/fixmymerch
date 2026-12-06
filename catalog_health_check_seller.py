#!/usr/bin/env python3
"""FixMyMerch Catalog Health Check — SELLER version.

Works on any print-on-demand seller's own files. No account access, no
store login: the seller points it at a folder of design images and
(optionally) a simple listing file with each design's title and tags.

Inputs
  --images DIR     Folder of design images (PNG/JPG). Repeatable.
  --listing FILE   Optional. CSV or Markdown listing. Repeatable.
                   CSV columns (any of): name/file, title, tags
                   (tags separated by commas, semicolons or pipes).
                   Markdown: a table with those columns, OR the
                   FixMyMerch "kit" format (### N — slug — file: x.png
                   with **Title:** and **Tags:** lines).
  --out FILE       Report path (default: fixmymerch-health-check.md).
  --shop NAME      Label shown at the top of the report.

Checks
  1. Listing entries with no image file, and image files with no
     listing entry (only when a listing is supplied).
  2. Tag rules per platform:
       Redbubble  — max 15 tags.
       TeePublic  — each tag is typed into its own box (100-char limit).
       Etsy       — max 13 tags, each max 20 characters.
  3. Exact duplicates (same artwork AND same colors) — uploading the
     same design twice can get listings removed.
  4. Color variants (same artwork, different colors/crop) — normally
     fine to keep; reported so the seller knows they are intentional.
  5. FIT CHECK v3 — aspect ratio of the artwork vs common product
     print-area shapes (wide / tall / square families). A strong shape
     mismatch means cropping on that product family. This is a
     heads-up flag, never a hard fail.
  6. Very small files that may print soft on large products.

Output: a plain-language Markdown report — per design, what is wrong
and what to do about it.
"""
import argparse, csv, glob, os, re, sys
import numpy as np
from PIL import Image

# ---------------- platform tag rules ----------------
RB_TAG_CAP = 15        # Redbubble: max 15 tags per design
ETSY_TAG_CAP = 13      # Etsy: max 13 tags per listing
ETSY_TAG_MAXLEN = 20   # Etsy: max 20 characters per tag
TP_TAG_MAXLEN = 100    # TeePublic: tag box accepts up to 100 chars per tag

# ---------------- fit check v3 ----------------
# Product print areas fall into three shape families. A design whose
# own shape is far from a family's shape gets cropped (or shrunk with
# empty bands) on those products.
WIDE_PRODUCTS = "wide products (mugs, mouse pads, desk mats, laptop sleeves)"
TALL_PRODUCTS = "tall products (phone cases, tote bags, posters in portrait)"
SQUARE_PRODUCTS = "square products (stickers, coasters, square pillows, magnets)"
WIDE_RATIO = 1.6       # artwork at least this wide-vs-tall counts as "wide art"
TALL_RATIO = 0.625     # artwork at most this wide-vs-tall counts as "tall art"
SMALL_SIDE = 2500      # long side under this may print soft on big products

IMG_EXTS = (".png", ".jpg", ".jpeg", ".webp")


# ---------------- listing parsers ----------------
def split_tags(raw):
    if raw is None:
        return []
    parts = re.split(r"[,;|]", str(raw))
    return [p.strip() for p in parts if p.strip()]


def parse_csv_listing(path):
    rows = []
    with open(path, newline="", encoding="utf-8-sig") as f:
        rdr = csv.DictReader(f)
        if not rdr.fieldnames:
            return rows
        norm = {fn: (fn or "").strip().lower() for fn in rdr.fieldnames}
        def pick(row, *names):
            for key, low in norm.items():
                if low in names:
                    v = row.get(key)
                    if v not in (None, ""):
                        return v
            return ""
        for i, row in enumerate(rdr, start=1):
            name = pick(row, "name", "design", "design name", "file", "filename", "image")
            title = pick(row, "title", "listing title")
            tags = split_tags(pick(row, "tags", "tag", "keywords"))
            rows.append({"name": str(name).strip() or (title or f"row {i}"),
                         "title": str(title).strip(), "tags": tags,
                         "file": str(name).strip() if str(name).strip().lower().endswith(IMG_EXTS) else ""})
    return rows


def parse_md_listing(path):
    text = open(path, encoding="utf-8").read()
    rows = []
    # Kit format: ### N — slug — file: NN-name.png / **Title:** / **Tags:**
    blocks = re.split(r"\n### ", text)
    kit_found = False
    for b in blocks[1:]:
        m = re.match(r"(\d+)\s*—.*?file:\s*([^\s]+\.(?:png|jpg|jpeg|webp))", b, re.S | re.I)
        if not m:
            continue
        kit_found = True
        num, fname = m.group(1), m.group(2)
        tm = re.search(r"\*\*Title:\*\*\s*(.+)", b)
        gm = re.search(r"\*\*Tags:\*\*\s*(.+)", b)
        rows.append({"name": f"#{num}",
                     "title": tm.group(1).strip() if tm else "",
                     "tags": split_tags(gm.group(1)) if gm else [],
                     "file": fname})
    if kit_found:
        return rows
    # Markdown table format: | name | title | tags |
    lines = [ln for ln in text.splitlines() if ln.strip().startswith("|")]
    if len(lines) >= 2:
        def cells(ln):
            return [c.strip() for c in ln.strip().strip("|").split("|")]
        header = [h.lower() for h in cells(lines[0])]
        def idx(*names):
            for n in names:
                if n in header:
                    return header.index(n)
            return -1
        ni, ti, gi = idx("name", "design", "file", "filename", "image"), idx("title", "listing title"), idx("tags", "tag", "keywords")
        for ln in lines[1:]:
            if set(ln) <= set("|-: "):
                continue
            cs = cells(ln)
            get = lambda i: cs[i] if 0 <= i < len(cs) else ""
            name = get(ni) or get(ti)
            rows.append({"name": name, "title": get(ti), "tags": split_tags(get(gi)),
                         "file": name if name.lower().endswith(IMG_EXTS) else ""})
    return rows


def load_listings(paths):
    rows = []
    for p in paths or []:
        if p.lower().endswith(".csv"):
            rows.extend(parse_csv_listing(p))
        else:
            rows.extend(parse_md_listing(p))
    return rows


# ---------------- image inventory + analysis ----------------
def inventory(dirs):
    files = {}  # basename -> path
    for d in dirs:
        for ext in IMG_EXTS:
            for p in glob.glob(os.path.join(d, "*" + ext)) + glob.glob(os.path.join(d, "*" + ext.upper())):
                files.setdefault(os.path.basename(p), p)
    return files


def analyze(path):
    """Return dict with size, artwork (non-transparent) size, opacity,
    128x128 RGB thumb and alpha mask. Raises on unreadable files."""
    im = Image.open(path)
    im.load()
    rgba = im.convert("RGBA")
    w, h = rgba.size
    a = rgba.split()[3]
    mn, _mx = a.getextrema()
    opaque = mn == 255
    bbox = a.getbbox()
    if bbox and not opaque:
        art_w, art_h = bbox[2] - bbox[0], bbox[3] - bbox[1]
    else:
        art_w, art_h = w, h
    small = rgba.resize((128, 128))
    arr = np.asarray(small).astype(np.float32)
    info = {"w": w, "h": h, "opaque": bool(opaque),
            "art_w": art_w, "art_h": art_h,
            "thumb": arr[:, :, :3], "alpha": arr[:, :, 3]}
    rgba.close(); im.close()
    return info


def fmt_ratio(r):
    if r >= 1:
        return f"{r:.1f}× as wide as it is tall"
    return f"{1/r:.1f}× as tall as it is wide"


def fit_flags(info):
    """FIT CHECK v3: artwork aspect ratio vs product shape families."""
    if not info.get("art_h"):
        return []
    r = info["art_w"] / info["art_h"]
    out = []
    if r >= WIDE_RATIO:
        out.append(
            f"Shape heads-up: this artwork is {fmt_ratio(r)}. On {TALL_PRODUCTS} "
            "the top and bottom will be cropped off (or the design prints small "
            "with empty space above and below). It will also lose its top and "
            f"bottom edges on {SQUARE_PRODUCTS}. It fits {WIDE_PRODUCTS} and "
            "landscape shirts/posters best. If you sell it on tall or square "
            "products, consider making a taller version for those.")
    elif r <= TALL_RATIO:
        out.append(
            f"Shape heads-up: this artwork is {fmt_ratio(r)}. On {WIDE_PRODUCTS} "
            "the sides will be cropped off (or the design prints small with "
            "empty space on both sides). It will also lose its side edges on "
            f"{SQUARE_PRODUCTS}. It fits {TALL_PRODUCTS} and portrait posters "
            "best. If you sell it on wide or square products, consider making "
            "a wider version for those.")
    return out


# ---------------- main ----------------
def main():
    ap = argparse.ArgumentParser(description="FixMyMerch catalog health check (seller version)")
    ap.add_argument("--images", action="append", required=True, help="Folder of design images (repeatable)")
    ap.add_argument("--listing", action="append", default=[], help="CSV or Markdown listing file (repeatable)")
    ap.add_argument("--out", default="fixmymerch-health-check.md", help="Report output path")
    ap.add_argument("--shop", default="Your catalog", help="Label for the report header")
    args = ap.parse_args()

    files = inventory(args.images)
    listings = load_listings(args.listing)

    # ---- match listings to files ----
    by_stem = {}
    for base in files:
        by_stem.setdefault(os.path.splitext(base)[0].lower(), base)
    by_leadnum = {}
    for base in files:
        m = re.match(r"(\d+)[-_ ]", base)
        if m:
            by_leadnum.setdefault(m.group(1), base)

    def match_file(row):
        cand = row.get("file") or row.get("name", "")
        if cand in files:
            return cand
        low = cand.lower()
        if low in by_stem.values():
            return low
        stem = os.path.splitext(low)[0]
        if stem in by_stem:
            return by_stem[stem]
        m = re.match(r"#?(\d+)\b", cand)
        if m and m.group(1) in by_leadnum:
            return by_leadnum[m.group(1)]
        return None

    designs = {}   # key -> {display, file, title, tags, problems[(sev,text)], info}
    def design(key, display):
        return designs.setdefault(key, {"display": display, "file": None,
                                        "title": "", "tags": None, "problems": []})

    matched_files = set()
    for row in listings:
        base = match_file(row)
        key = base if base else f"listing:{row['name']}"
        d = design(key, row["name"] if not base else (row["name"] or base))
        if base:
            d["file"] = base
            matched_files.add(base)
        d["title"] = row["title"]
        d["tags"] = row["tags"]
        if not base:
            d["problems"].append(("fix",
                "No image file found for this listing entry. "
                "Fix: add the design file to the images folder (with the same "
                "name as in your listing), or remove the entry if the design "
                "was retired."))
    for base in sorted(files):
        if base not in matched_files:
            d = design(base, os.path.splitext(base)[0])
            d["file"] = base
            if listings:
                d["problems"].append(("note",
                    "This image has no entry in your listing file, so its "
                    "title and tags could not be checked. Fix: add a row for "
                    "it to your listing if it is a live design."))

    # ---- per-image analysis ----
    infos = {}
    for base, path in sorted(files.items()):
        try:
            infos[base] = analyze(path)
        except Exception as e:
            d = design(base, os.path.splitext(base)[0])
            d["file"] = base
            d["problems"].append(("fix", f"This file could not be opened as an image ({e}). "
                                          "Fix: re-export it as a PNG or JPG and run the check again."))
    for base, info in infos.items():
        d = designs.get(base)
        if d is None:
            continue
        for text in fit_flags(info):
            d["problems"].append(("note", text))
        if max(info["w"], info["h"]) < SMALL_SIDE:
            d["problems"].append(("note",
                f"Small file: {info['w']}×{info['h']}px. It may look soft or "
                "blurry on large products (posters, tapestries, blankets). "
                "Fix: export a larger version (3000px+ on the long side) if "
                "you sell it on big products."))

    # ---- tag checks ----
    for key, d in designs.items():
        if d["tags"] is None:
            continue
        tags, n = d["tags"], len(d["tags"])
        if n > RB_TAG_CAP:
            d["problems"].append(("fix",
                f"Too many tags for Redbubble: {n} tags, but Redbubble allows "
                f"a maximum of {RB_TAG_CAP}. The extra tags will be dropped or "
                "the upload can fail. Fix: cut it down to your "
                f"{RB_TAG_CAP} strongest tags."))
        elif 0 < n < RB_TAG_CAP:
            d["problems"].append(("note",
                f"Tags: using {n} of the {RB_TAG_CAP} tag slots Redbubble "
                "allows. Not a problem — but each extra relevant tag is a "
                "free chance for buyers to find this design."))
        elif n == 0:
            d["problems"].append(("fix",
                "No tags listed for this design. Tags are how buyers find "
                "your work in search. Fix: add up to "
                f"{RB_TAG_CAP} tags describing the design."))
        long_tp = [t for t in tags if len(t) > TP_TAG_MAXLEN]
        if long_tp:
            d["problems"].append(("fix",
                "Too long for TeePublic: TeePublic's tag box takes at most "
                f"{TP_TAG_MAXLEN} characters per tag, and these are longer: "
                + ", ".join(f'"{t[:40]}…"' if len(t) > 40 else f'"{t}"' for t in long_tp)
                + ". Fix: shorten them before uploading there."))
        etsy_problems = []
        if n > ETSY_TAG_CAP:
            etsy_problems.append(f"{n} tags (Etsy allows {ETSY_TAG_CAP})")
        toolong = [t for t in tags if len(t) > ETSY_TAG_MAXLEN]
        if toolong:
            etsy_problems.append("tags over Etsy's 20-character limit: "
                                 + ", ".join(f'"{t}" ({len(t)} chars)' for t in toolong))
        if etsy_problems:
            d["problems"].append(("note",
                "If you sell this on Etsy: the tags need rework — "
                + "; ".join(etsy_problems)
                + ". Fix: keep a separate Etsy tag set (max 13 tags, each "
                  "20 characters or less). Your Redbubble/TeePublic tags can "
                  "stay as they are."))

    # ---- duplicate / variant scan ----
    bases = [b for b in sorted(infos)]
    dup_pairs, variant_pairs = [], []
    for i in range(len(bases)):
        for j in range(i + 1, len(bases)):
            a, b = bases[i], bases[j]
            ia, ib = infos[a], infos[b]
            rgb_diff = float(np.abs(ia["thumb"] - ib["thumb"]).mean())
            if rgb_diff < 8:
                dup_pairs.append((a, b, round(rgb_diff, 1)))
                continue
            al_diff = float(np.abs(ia["alpha"] - ib["alpha"]).mean()) / 255.0 * 100.0
            if al_diff < 6 and not (ia["opaque"] and ib["opaque"]):
                variant_pairs.append((a, b, round(al_diff, 1)))
    disp = lambda base: designs.get(base, {}).get("display", base)
    for a, b, diff in dup_pairs:
        for x, y in ((a, b), (b, a)):
            designs[x]["problems"].append(("fix",
                f"Possible exact duplicate of {disp(y)} ({y}) — same artwork "
                "and same colors. Uploading the same design twice can get a "
                "listing removed and wastes a daily upload slot. Fix: keep "
                "one, delete or retire the other. (If you meant to upload a "
                "different version, double-check the file.)"))
    for a, b, al in variant_pairs:
        for x, y in ((a, b), (b, a)):
            designs[x]["problems"].append(("note",
                f"Same artwork as {disp(y)} ({y}) in different colors or a "
                "different crop. That is normally fine — color versions are "
                "separate designs. This note is just so you know the pair "
                "was spotted and it is intentional, not a mistaken re-upload."))

    # ---- report ----
    n_fix_designs = sum(1 for d in designs.values() if any(s == "fix" for s, _ in d["problems"]))
    n_note_designs = sum(1 for d in designs.values() if d["problems"] and not any(s == "fix" for s, _ in d["problems"]))
    n_clean = sum(1 for d in designs.values() if not d["problems"])
    L = []
    L.append(f"# FixMyMerch Catalog Health Check — {args.shop}")
    L.append("")
    L.append(f"Checked **{len(files)} design files**"
             + (f" and **{len(listings)} listing entries**." if listings else ".")
             + " No store login needed — this report is made from your own files.")
    L.append("")
    L.append("## Summary")
    L.append(f"- Designs with something to fix: **{n_fix_designs}**")
    L.append(f"- Designs with heads-ups only (no fix needed): **{n_note_designs}**")
    L.append(f"- Designs that look clean: **{n_clean}**")
    L.append(f"- Possible exact duplicates: **{len(dup_pairs)} pair(s)**")
    L.append(f"- Color-variant pairs (usually fine): **{len(variant_pairs)} pair(s)**")
    L.append(f"- Shape/fit heads-ups: **{sum(1 for d in designs.values() for s, t in d['problems'] if t.startswith('Shape heads-up'))}**")
    L.append("")
    L.append("Tag rules used: Redbubble max 15 tags · TeePublic max 100 characters per tag · "
             "Etsy max 13 tags and 20 characters per tag.")
    fix_list = [(k, d) for k, d in sorted(designs.items()) if any(s == "fix" for s, _ in d["problems"])]
    note_list = [(k, d) for k, d in sorted(designs.items()) if d["problems"] and not any(s == "fix" for s, _ in d["problems"])]
    if fix_list:
        L.append("")
        L.append("## Needs fixing")
        for _k, d in fix_list:
            L.append("")
            L.append(f"### {d['display']}" + (f" — {d['title']}" if d["title"] else "") + (f" ({d['file']})" if d["file"] else ""))
            for sev, text in d["problems"]:
                L.append(f"- {'**Fix:** ' if sev == 'fix' else ''}{text}")
    if note_list:
        L.append("")
        L.append("## Heads-ups (no fix required)")
        for _k, d in note_list:
            L.append("")
            L.append(f"### {d['display']}" + (f" — {d['title']}" if d["title"] else "") + (f" ({d['file']})" if d["file"] else ""))
            for _sev, text in d["problems"]:
                L.append(f"- {text}")
    if n_clean:
        L.append("")
        L.append("## Looks clean")
        L.append(", ".join(d["display"] for _k, d in sorted(designs.items()) if not d["problems"]))
    L.append("")
    L.append("---")
    L.append("What was checked: file/listing match, tag counts and lengths for Redbubble, "
             "TeePublic and Etsy, exact duplicates, color variants, artwork shape vs product "
             "print areas (fit check), and file size. Shape heads-ups are warnings, not "
             "failures — plenty of sellers sell one design on every product; the flag just "
             "shows where cropping will bite.")
    report = "\n".join(L) + "\n"
    with open(args.out, "w", encoding="utf-8") as f:
        f.write(report)
    print(f"Designs checked: {len(designs)} | files: {len(files)} | listings: {len(listings)}")
    print(f"Fix-needed designs: {n_fix_designs} | heads-up only: {n_note_designs} | clean: {n_clean}")
    print(f"Dup pairs: {[(disp(a), disp(b)) for a, b, _ in dup_pairs]}")
    print(f"Variant pairs: {[(disp(a), disp(b)) for a, b, _ in variant_pairs]}")
    print(f"Report written to {args.out}")


if __name__ == "__main__":
    main()
