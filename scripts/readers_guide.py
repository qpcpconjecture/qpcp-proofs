#!/usr/bin/env python3
"""The reader's guide to the two latest reports: docs/volumes/readers-guide.json and readers-guide.html.

A navigation aid; it describes no result; the PDF is authoritative. For the consolidated report after Continuation 49
(qpcp_continuation_50-consolidated.pdf) and Continuation 51 (qpcp_continuation_51.pdf) it gives the parts and
sections with their PDF page ranges, and a table from the series' internal page labels ("R 29", "B14") to PDF page
numbers. It is generated, never written by hand, from the PDFs themselves by text extraction (scripts/pdf_text.py,
standard library only):

  Continuation 50 (consolidated). The parts, their titles, main questions, PDF start pages and page counts are read
    from the table on PDF page 2 ("Where to find the proofs"). Each page's label is its running footer number
    ("A  02" on parts A-P, "02" on parts V-F) with the part letter of its running "X / CONTENTS" link; its heading is
    its running header ("02 / READING GUIDE"). The report has no section list of its own: each page is one entry,
    and the heading is the nearest thing to a section title. Labels are written as the report cites them: "R 29".
  Continuation 51. The parts and sections, with their page ranges, are read from the contents on PDF page 2; pages
    run continuously, and each page's running footer prints its own PDF page number ("04  /  139"). Each page's label
    and heading come from its running header ("A01 / THE MEASUREMENT MODEL"). Pages 1-3 (cover, contents, overview)
    carry no label.

Every row is checked against the page it names before it is written: the page exists, carries the label in its own
running header or footer and the heading it claims, the labels of each part run 1, 2, 3, ... without a gap from the
part's first page to its last, and the part ranges are exactly those of the contents page. A label that cannot be
verified is left out and listed under "omitted"; the build fails if the part or section ranges cannot be verified.
tests/test_readers_guide.py checks the written files against the PDFs again.

    python3 -I scripts/readers_guide.py render            print the JSON
    python3 -I scripts/readers_guide.py render --write    write docs/volumes/readers-guide.json and .html
"""
import hashlib
import html
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pdf_text  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
V = ROOT / "docs" / "volumes"
OUT_JSON = V / "readers-guide.json"
OUT_HTML = V / "readers-guide.html"
SCHEMA = "qpcp-readers-guide/1"
LABEL = "navigation aid; describes no result; the PDF is authoritative"
C50 = "qpcp_continuation_50-consolidated.pdf"
C51 = "qpcp_continuation_51.pdf"
SITE = "https://qpcpconjecture.github.io/qpcp-proofs/volumes/"


class Fault(Exception):
    pass


def flat(t):
    return re.sub(r"\s+", " ", t).strip()


def clean(t):
    """Text that decoded fully: no replacement character and no control character."""
    return not any(ch == "\ufffd" or ord(ch) < 32 for ch in t)


# ---------------------------------------------------------------- what each page carries, by position

def c50_page(runs):
    """(letter, number, heading) as the page's own running header and footer give them; None where absent."""
    letter = [m.group(1) for r in runs if abs(r.y - 756) < 1 for m in [re.fullmatch(r"([A-Z])\s+/\s+CONTENTS", r.text)] if m]
    foot = [m.groups() for r in runs if abs(r.y - 26) < 1 and r.x > 500 for m in [re.fullmatch(r"(?:([A-Z])\s+)?(\d{2,3})", r.text)] if m]
    head = [flat(r.text) for r in runs if 700 < r.y < 730 and r.size < 11 and "/" in r.text]
    if len(letter) != 1 or len(foot) != 1 or (foot[0][0] and foot[0][0] != letter[0]):
        return None
    return letter[0], int(foot[0][1]), (head[0] if len(head) == 1 and clean(head[0]) else None)


def c51_page(runs):
    """(printed PDF page, label, heading); label and heading None on a page without a running label."""
    foot = [int(m.group(1)) for r in runs if abs(r.y - 27) < 1 for m in [re.fullmatch(r"(\d{2,3})\s+/\s+(\d{2,3})", r.text)] if m]
    head = [flat(r.text) for r in runs if 690 < r.y < 730 and re.match(r"[A-E]\d{2}\s+/", r.text)]
    part = [m.group(1) for r in runs if abs(r.y - 757) < 1 for m in [re.fullmatch(r"PART ([A-E])\s+/.*", r.text)] if m]
    label = re.match(r"([A-E]\d{2})\s+/", head[0]).group(1) if len(head) == 1 else None
    return (foot[0] if len(foot) == 1 else None, label, head[0] if len(head) == 1 and clean(head[0]) else None,
            part[0] if len(part) == 1 else None)


def rows(runs, ytol=1.0):
    """Runs grouped into rows by baseline, top to bottom; each row's cells are lists of runs by x start."""
    out = []
    for r in sorted(runs, key=lambda r: (-r.y, r.x)):
        if out and abs(out[-1][0] - r.y) < ytol:
            out[-1][1].append(r)
        else:
            out.append([r.y, [r]])
    return out


# ---------------------------------------------------------------- the contents pages

def c50_parts(runs):
    """The part table on page 2: letter, title, main question, PDF start, page count."""
    rs = rows(runs)
    parts = []
    for k, (y, cells) in enumerate(rs):
        left = "".join(r.text for r in cells if r.x < 300)
        right = "".join(r.text for r in cells if r.x >= 300)
        m, n = re.fullmatch(r"([A-Z]) (.+)", left), re.fullmatch(r"(\d+) (\d+)", right)
        if m and n:
            q = "".join(r.text for r in rs[k + 1][1]) if k + 1 < len(rs) else ""
            parts.append({"part": m.group(1), "title": flat(m.group(2)), "question": flat(q),
                          "pdfStart": int(n.group(1)), "pages": int(n.group(2))})
    return parts


def c51_contents(runs):
    """The contents on page 2: parts (a letter row, then title and range) and their sections (title and range)."""
    parts, letter = [], None
    for y, cells in rows(runs, ytol=1.5):
        cells = sorted(cells, key=lambda r: r.x)
        texts = [flat(r.text) for r in cells]
        rng = re.fullmatch(r"(\d{2,3})\u2013(\d{2,3})", texts[-1]) if texts else None
        if len(texts) == 3 and re.fullmatch(r"[A-E]", texts[0]) and rng and cells[1].size > 14:
            parts.append({"part": texts[0], "title": texts[1], "pdfStart": int(rng.group(1)),
                          "pdfEnd": int(rng.group(2)), "sections": []})
        elif len(texts) == 2 and rng and parts and cells[0].size < 12:
            parts[-1]["sections"].append({"title": texts[0], "pdfStart": int(rng.group(1)), "pdfEnd": int(rng.group(2))})
    return parts


# ---------------------------------------------------------------- the guide

def build_c50(pages):
    parts = c50_parts(pages[1])
    if not parts:
        raise Fault(f"{C50}: no part table on page 2")
    labels, omitted, at = [], [], 1
    for p in parts:
        p["pdfEnd"] = p["pdfStart"] + p["pages"] - 1
        if p["pdfStart"] != at:
            raise Fault(f"{C50}: part {p['part']} starts at {p['pdfStart']}, after page {at - 1}")
        at = p["pdfEnd"] + 1
        seen = []
        for k, pdf in enumerate(range(p["pdfStart"], p["pdfEnd"] + 1), 1):
            got = c50_page(pages[pdf - 1]) if pdf <= len(pages) else None
            label = f"{p['part']} {k}"
            if got is None or got[:2] != (p["part"], k) or got[2] is None:
                omitted.append({"label": label, "pdf": pdf, "why": "the page's running header or footer does not show it"})
                continue
            seen.append(k)
            labels.append({"label": label, "pdf": pdf, "heading": got[2]})
        if len(seen) < p["pages"] // 2:
            raise Fault(f"{C50}: part {p['part']}'s pages do not carry its labels")
    if at - 1 != len(pages):
        raise Fault(f"{C50}: the part table covers {at - 1} pages of {len(pages)}")
    for p in parts:
        del p["pages"]
    return {"parts": parts, "labels": labels, "omitted": omitted,
            "labelForm": "Part letter, a space, the part's own page number, as the report cites it: \"R 29\".",
            "contentsPage": 2,
            "sectionsNote": "The report's contents (page 2) list its parts only. Each label row gives the page's own running heading."}


def build_c51(pages):
    parts = c51_contents(pages[1])
    if [p["part"] for p in parts] != list("ABCDE"):
        raise Fault(f"{C51}: the contents on page 2 do not list parts A-E")
    infos = [c51_page(r) for r in pages]
    for i, inf in enumerate(infos, 1):
        if inf[0] is not None and inf[0] != i:
            raise Fault(f"{C51}: PDF page {i} prints page number {inf[0]}")
    labels, omitted, at = [], [], parts[0]["pdfStart"]
    for p in parts:
        if p["pdfStart"] != at or not p["sections"]:
            raise Fault(f"{C51}: part {p['part']} does not follow on from the previous one")
        s_at = p["pdfStart"]
        for s in p["sections"]:
            if s["pdfStart"] != s_at or s["pdfEnd"] < s["pdfStart"]:
                raise Fault(f"{C51}: section {s['title']!r} does not follow on")
            s_at = s["pdfEnd"] + 1
        if s_at - 1 != p["pdfEnd"]:
            raise Fault(f"{C51}: the sections of part {p['part']} do not end with it")
        at = p["pdfEnd"] + 1
        for k, pdf in enumerate(range(p["pdfStart"], p["pdfEnd"] + 1), 1):
            printed, label, heading, part = infos[pdf - 1]
            want = f"{p['part']}{k:02d}"
            if printed != pdf or label != want or part != p["part"] or heading is None:
                omitted.append({"label": want, "pdf": pdf, "why": "the page's running header or footer does not show it"})
                continue
            labels.append({"label": want, "pdf": pdf, "heading": heading})
    if at - 1 != len(pages):
        raise Fault(f"{C51}: the contents cover {at - 1} pages of {len(pages)}")
    unlabelled = list(range(1, parts[0]["pdfStart"]))
    return {"parts": parts, "labels": labels, "omitted": omitted, "unlabelled": unlabelled,
            "labelForm": "Part letter and the part's own two-digit page number, as the running header prints it: \"B14\".",
            "contentsPage": 2}


def build(contents=None):
    """contents: file name -> bytes (default: the files in docs/volumes)."""
    files = []
    for name, fn, title in ((C50, build_c50, "Ordinary Quantum PCP after Continuation 49 (the consolidated report after Continuation 49, session 50)"),
                            (C51, build_c51, "Quantum PCP | Continuation 51")):
        data = contents[name] if contents is not None else (V / name).read_bytes()
        try:
            pages = pdf_text.pages(data)
        except pdf_text.PdfError as e:
            raise Fault(f"{name}: {e}")
        g = fn(pages)
        files.append(dict({"file": name, "title": title, "link": name, "sha256": hashlib.sha256(data).hexdigest(),
                           "pages": len(pages)}, **g))
    return {
        "schema": SCHEMA,
        "label": LABEL,
        "source": "Generated from the two PDFs' own contents pages and running headers and footers, by text extraction, "
                  "by scripts/readers_guide.py. Every row was checked against the page it names.",
        "links": "Each link is relative to this file's own URL. Open a PDF at a page with #page=N.",
        "ranges": "A range such as \"V 42-44\" or \"B14-B15\" runs from the first label's page to the last label's page.",
        "files": files,
    }


def render_json(guide):
    return json.dumps(guide, indent=1, ensure_ascii=False) + "\n"


def _a(file, pdf, text=None):
    return f'<a href="{file}#page={pdf}">{html.escape(text if text is not None else str(pdf))}</a>'


def render_html(guide):
    out = ['<!DOCTYPE html>', '<html lang="en">', '<head>', '<meta charset="utf-8">',
           '<meta name="viewport" content="width=device-width, initial-scale=1">',
           "<title>Reader's guide to the two latest reports · qpcp-proofs</title>",
           '<link rel="stylesheet" href="../assets/site.css">', '</head>', '<body>', '<main class="wrap">',
           "  <h1>Reader's guide to the two latest reports</h1>",
           f'  <p class="note small sans" id="guide-label"><b>{html.escape(LABEL[0].upper() + LABEL[1:])}.</b> '
           'It says where things are in the two PDFs, nothing about whether they are right. Both PDFs: unreviewed '
           'manuscript; not machine-checked or externally refereed.</p>',
           '  <p class="small sans">Generated from the PDFs\' own contents pages and running headers and footers by '
           'scripts/readers_guide.py; every row was checked against the page it names. The same data, for agents: '
           '<a href="readers-guide.json">readers-guide.json</a>. Back to <a href="../research.html">Research</a> · '
           '<a href="../volumes.html">all volumes</a>.</p>',
           f'  <p class="small sans">{html.escape(guide["ranges"])} Page numbers below are PDF page numbers; each '
           'opens the PDF at that page.</p>']
    for f in guide["files"]:
        fid = "c50" if f["file"] == C50 else "c51"
        out += [f'  <h2 id="{fid}">{html.escape(f["title"])}</h2>',
                f'  <p class="small sans"><a href="{f["file"]}">{html.escape(f["file"])}</a>, {f["pages"]} pages, '
                f'SHA-256 <span class="mono small">{f["sha256"]}</span>. Labels: {html.escape(f["labelForm"])}</p>']
        if f.get("sectionsNote"):
            out.append(f'  <p class="small sans">{html.escape(f["sectionsNote"])}</p>')
        out += [f'  <h3 id="{fid}-parts">Parts and sections</h3>', f'  <table id="{fid}-parts-table">',
                '    <tr><th>Part</th><th>Title</th><th>PDF pages</th></tr>']
        for p in f["parts"]:
            q = f'<br><span class="muted small">{html.escape(p["question"])}</span>' if p.get("question") else ""
            out.append(f'    <tr><td>{p["part"]}</td><td><b>{html.escape(p["title"])}</b>{q}</td>'
                       f'<td>{_a(f["file"], p["pdfStart"])}&ndash;{_a(f["file"], p["pdfEnd"])}</td></tr>')
            for s in p.get("sections", []):
                out.append(f'    <tr><td></td><td>{html.escape(s["title"])}</td>'
                           f'<td>{_a(f["file"], s["pdfStart"])}&ndash;{_a(f["file"], s["pdfEnd"])}</td></tr>')
        out += ['  </table>', f'  <h3 id="{fid}-labels">Labels to PDF pages</h3>', f'  <table id="{fid}-labels-table">',
                '    <tr><th>Label</th><th>PDF page</th><th>Running heading</th></tr>']
        for r in f["labels"]:
            out.append(f'    <tr><td>{html.escape(r["label"])}</td><td>{_a(f["file"], r["pdf"])}</td>'
                       f'<td>{html.escape(r["heading"])}</td></tr>')
        out.append('  </table>')
        if f.get("unlabelled"):
            out.append(f'  <p class="small sans">Pages {", ".join(str(n) for n in f["unlabelled"])} carry no label '
                       '(cover, contents and overview).</p>')
        if f["omitted"]:
            out.append('  <p class="small sans">Left out because the page does not show them: '
                       + ", ".join(html.escape(o["label"]) for o in f["omitted"]) + '.</p>')
    out += ['</main>', '</body>', '</html>', '']
    return "\n".join(out)


def main(argv):
    if not argv or argv[0] != "render":
        print(__doc__, file=sys.stderr)
        return 2
    try:
        guide = build()
    except Fault as e:
        print(f"readers_guide: {e}", file=sys.stderr)
        return 1
    if "--write" in argv:
        OUT_JSON.write_text(render_json(guide))
        OUT_HTML.write_text(render_html(guide))
    else:
        sys.stdout.write(render_json(guide))
    for f in guide["files"]:
        print(f"{f['file']}: {len(f['labels'])} labels, {len(f['omitted'])} omitted", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
