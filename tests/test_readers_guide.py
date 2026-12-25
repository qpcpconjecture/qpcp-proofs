#!/usr/bin/env python3
"""The reader's guide to the two latest reports (docs/volumes/readers-guide.json and .html, scripts/readers_guide.py).

    python3 -I tests/test_readers_guide.py

  1. Generated: both files are exactly what scripts/readers_guide.py renders from the two PDFs.
  2. Labelled "navigation aid; describes no result; the PDF is authoritative", in the JSON and on the page; each
     file's SHA-256 and page count are the PDF's.
  3. Every row's page exists and contains what the row claims, read again from the page here (scripts/pdf_text.py
     reads the text; the matching below is this test's own):
       a label row: the page's running footer or header shows the label (the consolidated report: the part letter in
         its "X / CONTENTS" link and the part page number in the footer; Continuation 51: "B14 / ..." in the header
         and the PDF page number in the footer "35  /  139"), and the page shows the running heading the row gives;
       a part or section row: its first and last pages exist, the contents page (page 2) shows its title, and its first
         and last pages carry its first and last labels.
     The parts cover every page once, in order; each part's labels run 1, 2, 3, ... without a gap.
  4. The Research page's "where to read first" line and START.md link the guide; the two read-first entries of
     docs/volumes/index.json carry its fields (checked by tests/test_volumes_json.py against the generator).
  Negative cases, on in-memory copies, show that each check can fail.
"""
import copy
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import pdf_text  # noqa: E402
import readers_guide as rg  # noqa: E402

FAILS = []


def check(desc, okay, detail=""):
    print(("ok   " if okay else "FAIL ") + desc + ("" if okay else f"\n     {str(detail)[:1500]}"))
    if not okay:
        FAILS.append(desc)


V = ROOT / "docs" / "volumes"
DATA = {n: (V / n).read_bytes() for n in (rg.C50, rg.C51)}
PAGES = {n: pdf_text.pages(b) for n, b in DATA.items()}
LABEL = "navigation aid; describes no result; the PDF is authoritative"
GUIDE_URL = "https://qpcpconjecture.github.io/qpcp-proofs/volumes/readers-guide.html"


def texts(pages, pdf):
    return [re.sub(r"\s+", " ", r.text).strip() for r in pages[pdf - 1]]


def label_ok(name, pages, row):
    pdf = row.get("pdf")
    if not isinstance(pdf, int) or not 1 <= pdf <= len(pages):
        return False
    t = texts(pages, pdf)
    if row.get("heading") not in t:
        return False
    if name == rg.C50:
        m = re.fullmatch(r"([A-Z]) (\d{1,3})", row["label"])
        n = f"{int(m.group(2)):02d}" if m else None
        return bool(m) and f"{m.group(1)} / CONTENTS" in t and (f"{m.group(1)} {n}" in t or n in t)
    m = re.fullmatch(r"([A-E])(\d{2})", row["label"])
    return bool(m) and row["heading"].startswith(row["label"] + " /") and f"{pdf:02d} / {len(pages)}" in t \
        and any(x.startswith(f"PART {m.group(1)} /") for x in t)


def first_label(name, part, k):
    return f"{part} {k}" if name == rg.C50 else f"{part}{k:02d}"


def guide_problems(guide, pages_by_file, data_by_file):
    out = []
    if guide.get("label") != LABEL:
        out.append("2. the guide's label is not the navigation-aid label")
    if sorted(f.get("file") for f in guide.get("files", [])) != sorted(data_by_file):
        out.append("the guide does not cover exactly the two reports")
    for f in guide.get("files", []):
        name, pages = f["file"], pages_by_file[f["file"]]
        if f.get("sha256") != hashlib.sha256(data_by_file[name]).hexdigest() or f.get("pages") != len(pages):
            out.append(f"2. {name}: SHA-256 or page count is not the file's")
        bad = [r.get("label") for r in f.get("labels", []) if not label_ok(name, pages, r)]
        if bad:
            out.append(f"3. {name}: rows whose page does not show their label and heading: {bad[:12]}")
        by_label = {r["label"]: r["pdf"] for r in f.get("labels", [])}
        if len(by_label) != len(f.get("labels", [])):
            out.append(f"3. {name}: a label is listed twice")
        contents = texts(pages, f.get("contentsPage", 2))
        at = f["parts"][0]["pdfStart"] if f.get("parts") else 0
        covered = sorted(f.get("unlabelled", [])) == list(range(1, at))
        for p in f.get("parts", []):
            span = (p.get("pdfStart"), p.get("pdfEnd"))
            if not all(isinstance(x, int) and 1 <= x <= len(pages) for x in span) or span[0] != at or span[1] < span[0]:
                out.append(f"3. {name}: part {p.get('part')} has pages {span}, not following on at {at}")
                covered = False
                continue
            at = span[1] + 1
            if not any(x.endswith(p["title"]) for x in contents):
                out.append(f"3. {name}: the contents page does not show part {p['part']}'s title")
            n = span[1] - span[0] + 1
            if by_label.get(first_label(name, p["part"], 1)) != span[0] or by_label.get(first_label(name, p["part"], n)) != span[1] \
                    or [by_label.get(first_label(name, p["part"], k)) for k in range(1, n + 1)] != list(range(span[0], span[1] + 1)):
                out.append(f"3. {name}: part {p['part']}'s labels do not run 1, 2, 3, ... over its pages")
            s_at = span[0]
            for s in p.get("sections", []):
                if (s.get("pdfStart"), s["title"] in contents) != (s_at, True) or not s_at <= s.get("pdfEnd", 0) <= span[1]:
                    out.append(f"3. {name}: section {s['title']!r} is not on the contents page with a range inside its part")
                s_at = s.get("pdfEnd", 0) + 1
            if p.get("sections") and s_at != span[1] + 1:
                out.append(f"3. {name}: part {p['part']}'s sections do not end with it")
        if not covered or at != len(pages) + 1:
            out.append(f"3. {name}: the parts do not cover every page once")
    return out


def page_problems(html_text, json_text, guide, research, start):
    out = []
    if json_text != rg.render_json(guide) or html_text != rg.render_html(guide):
        out.append("1. the written files are not what scripts/readers_guide.py renders from the PDFs")
    if "Navigation aid; describes no result; the PDF is authoritative." not in html_text:
        out.append("2. the page does not carry the label")
    rf = re.search(r'<p id="read-first">(.*?)</p>', research, re.S)
    if not rf or 'href="volumes/readers-guide.html"' not in rf.group(1) or LABEL not in re.sub(r"\s+", " ", rf.group(1)):
        out.append("4. the Research page's where-to-read-first line does not link the guide with its label")
    if not re.search(re.escape(LABEL) + r".{0,10}" + re.escape(GUIDE_URL), start):
        out.append("4. START.md does not link the guide with its label")
    return out


print("The reader's guide (docs/volumes/readers-guide.json and .html)")
try:
    BUILT = rg.build(DATA)
except rg.Fault as e:
    BUILT = None
    check("the guide builds from the PDFs", False, e)
GUIDE = json.loads((V / "readers-guide.json").read_text())
HTML = (V / "readers-guide.html").read_text()
RESEARCH = (ROOT / "docs" / "research.html").read_text()
START = (ROOT / "START.md").read_text()
real = guide_problems(GUIDE, PAGES, DATA)
check("2-3. every row's page exists and shows the label or heading it claims; the parts cover the PDFs", not real, real)
real = page_problems(HTML, (V / "readers-guide.json").read_text(), BUILT or {}, RESEARCH, START) if BUILT else ["no build"]
check("1, 4. the files are generated, labelled, and linked from Research and START.md", not real, real)
for f in GUIDE["files"]:
    print(f"     {f['file']}: {len(f['labels'])} labels, {len(f['omitted'])} left out, unlabelled pages {f.get('unlabelled', [])}")
check("every page of both PDFs has a label row, except Continuation 51's cover, contents and overview",
      [len(f["labels"]) + len(f.get("unlabelled", [])) for f in GUIDE["files"]] == [len(PAGES[f["file"]]) for f in GUIDE["files"]])
# The examples the series itself uses, against the pages the reports name for them.
EXAMPLES = {"R 29": 45, "V 42": 222, "V 44": 224, "Q 51": 98, "R 10": 26, "R 11": 27, "F 42": 399, "B14": 35, "B15": 36, "D13": 85}
have = {r["label"]: r["pdf"] for f in GUIDE["files"] for r in f["labels"]}
check("the series' own examples (R 29, V 42-44, Q 51, R 10-11, F 42, B14-B15, D13) map to their pages",
      all(have.get(k) == v for k, v in EXAMPLES.items()), {k: have.get(k) for k in EXAMPLES})


def edited(fn):
    g = copy.deepcopy(GUIDE)
    fn(g)
    return g


def c(i):
    return 0 if GUIDE["files"][0]["file"] == rg.C50 else 1


i50, i51 = c(0), 1 - c(0)
for label, g in (
        ("a label row shifted by one page", edited(lambda g: g["files"][i50]["labels"][40].update(pdf=g["files"][i50]["labels"][40]["pdf"] + 1))),
        ("a Continuation 51 row shifted by one page", edited(lambda g: g["files"][i51]["labels"][31].update(pdf=32 + 4))),
        ("a heading changed", edited(lambda g: g["files"][i51]["labels"][5].update(heading="A06 / A RESULT"))),
        ("a label on a page that does not exist", edited(lambda g: g["files"][i50]["labels"].append({"label": "F 49", "pdf": 406, "heading": "x"}))),
        ("a label with the wrong part letter", edited(lambda g: g["files"][i50]["labels"][20].update(label="Q 5"))),
        ("a row dropped", edited(lambda g: g["files"][i50]["labels"].pop(100))),
        ("a part range off by one", edited(lambda g: g["files"][i50]["parts"][2].update(pdfEnd=g["files"][i50]["parts"][2]["pdfEnd"] + 1))),
        ("a section range changed", edited(lambda g: g["files"][i51]["parts"][1]["sections"][0].update(pdfEnd=33))),
        ("a section title not on the contents page", edited(lambda g: g["files"][i51]["parts"][0]["sections"][1].update(title="A result"))),
        ("a wrong SHA-256", edited(lambda g: g["files"][i50].update(sha256="0" * 64))),
        ("the label dropped", edited(lambda g: g.update(label="navigation aid")))):
    check(f"negative: {label} fails", g != GUIDE and bool(guide_problems(g, PAGES, DATA)))
if BUILT:
    JS = (V / "readers-guide.json").read_text()
    for label, args in (
            ("a hand edit to the JSON", (HTML, JS.replace('"pdf": 45,', '"pdf": 46,', 1), BUILT, RESEARCH, START)),
            ("a hand edit to the page", (HTML.replace("<td>R 29</td>", "<td>R 28</td>", 1), JS, BUILT, RESEARCH, START)),
            ("the Research link dropped", (HTML, JS, BUILT, RESEARCH.replace('href="volumes/readers-guide.html"', 'href="volumes.html"', 1), START)),
            ("START.md without the guide", (HTML, JS, BUILT, RESEARCH, START.replace(GUIDE_URL, "", 1)))):
        check(f"negative: {label} fails", args != (HTML, JS, BUILT, RESEARCH, START) and bool(page_problems(*args)))

print(f"\n{'All checks passed.' if not FAILS else f'{len(FAILS)} check(s) failed.'}")
sys.exit(1 if FAILS else 0)
