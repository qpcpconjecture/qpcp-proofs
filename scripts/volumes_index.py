#!/usr/bin/env python3
"""The machine-readable index of the published research volumes, docs/volumes/index.json.

It is generated, never written by hand, from the Research volumes page (docs/volumes.html), the page its tests check
against the files and the archive manifests: Continuation 51 and the consolidated report after Continuation 49 from
their blocks above the table, then one entry per file row of the table (<tr ... data-file="...">), in page order.
Each entry gives the file name, the title and page count as the page shows them, the SHA-256 and byte count the page
shows, and a link relative to the index's own URL. tests/test_volumes_json.py checks every entry against the file.
The two read-first entries also carry the reader's guide fields (its label, links to readers-guide.html and
readers-guide.json, the label form, and the parts and sections with PDF page ranges), copied from
docs/volumes/readers-guide.json, which scripts/readers_guide.py generates from the PDFs.

    python3 -I scripts/volumes_index.py render            print the index
    python3 -I scripts/volumes_index.py render --write    write docs/volumes/index.json
"""
import html
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "volumes" / "index.json"
SCHEMA = "qpcp-volumes-index/1"
LABEL = ("Unreviewed manuscripts: agent-written research volumes; internal agent review reported; not machine-checked "
         "or externally refereed. None of them is a project result. Only steps formalized in Lean are project-verified.")
READ_FIRST = ("qpcp_continuation_50-consolidated.pdf", "qpcp_continuation_51.pdf")
GUIDE = ROOT / "docs" / "volumes" / "readers-guide.json"
GUIDE_ANCHOR = {"qpcp_continuation_50-consolidated.pdf": "c50", "qpcp_continuation_51.pdf": "c51"}
# Citation fields. The year is the year the file was published on this site; every published file so far was added
# in 2026 (tests/test_volumes_json.py compares it with each file's first commit when the history is available).
AUTHOR = "qpcp-proofs project"
YEAR = 2026
REPO_URL = "https://github.com/qpcpconjecture/qpcp-proofs"
STATUS = "AI-generated manuscript, not peer reviewed and not machine-checked"
REQUEST = "If you use these volumes, please cite the project and the specific file with its SHA-256."
_BIB = str.maketrans({c: "\\" + c for c in "&%$#_{}"})


def citation(e):
    """The citation of one volume: the fields, a plain-text form and a BibTeX form (the volumes page shows the
    Continuation 50 one as its worked example)."""
    key = "qpcp-proofs-" + re.sub(r"[^a-z0-9]+", "-", e["file"].lower().removesuffix(".pdf")).strip("-")
    end = "" if e["title"][-1:] in ".?!" else "."
    plain = (f"{AUTHOR} ({YEAR}). {e['title']}{end} File {e['file']}, SHA-256 {e['sha256']}. {REPO_URL}. {STATUS}.")
    bibtex = "\n".join([
        f"@misc{{{key},",
        f"  author       = {{{{{AUTHOR}}}}},",
        f"  year         = {{{YEAR}}},",
        f"  title        = {{{e['title'].translate(_BIB)}}},",
        f"  howpublished = {{File {e['file'].translate(_BIB)}, SHA-256 {e['sha256']}}},",
        f"  url          = {{{REPO_URL}}},",
        f"  note         = {{{STATUS}}}",
        "}"])
    return {"author": AUTHOR, "year": YEAR, "title": e["title"], "file": e["file"], "sha256": e["sha256"],
            "url": REPO_URL, "status": STATUS, "plain": plain, "bibtex": bibtex}


class Fault(Exception):
    pass


def text(fragment):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", fragment))).strip()


def top_block(page, anchor):
    """One of the two blocks above the table: its download link and its SHA-256."""
    m = re.search(r'<h2 id="%s">.*?</h2>\s*<p><a href="volumes/([^"]+)">(.*?) \(PDF, (\d+) pages, ([\d,]+) bytes\)</a></p>\s*'
                  r'<p class="small sans">SHA-256: <span class="mono" id="%s-sha256">([0-9a-f]{64})</span></p>'
                  % (anchor, anchor), page, re.S)
    if not m:
        raise Fault(f"the {anchor} block above the table has no download link and SHA-256 in the expected form")
    name, title, pages, size, sha = m.groups()
    return {"file": name, "title": text(title), "pages": int(pages), "bytes": int(size.replace(",", "")), "sha256": sha}


def table_rows(page):
    tables = re.findall(r'<table id="volumes-table"[^>]*>.*?</table>', page, re.S)
    if len(tables) != 1:
        raise Fault("the page does not have exactly one volumes table")
    rows = []
    for name, body in re.findall(r'<tr id="[^"]+" data-file="([^"]+)">(.*?)</tr>', tables[0], re.S):
        cells = re.findall(r"<td[^>]*>(.*?)</td>", body, re.S)
        link = re.findall(r'<a href="volumes/([^"]+)">PDF</a>, <span data-bytes>([\d,]+)</span> bytes<br>'
                          r'<span class="mono small" data-sha256>([0-9a-f]{64})</span>', body)
        pages = re.findall(r'<td class="num" data-pages>(\d+)</td>', body)
        if len(cells) < 4 or len(link) != 1 or link[0][0] != name or len(pages) != 1:
            raise Fault(f"the table row for {name} is not in the expected form")
        rows.append({"volume": text(cells[0]), "file": name, "title": text(cells[2]), "pages": int(pages[0]),
                     "bytes": int(link[0][1].replace(",", "")), "sha256": link[0][2]})
    return rows


def guide_fields(guide):
    """file name -> the reader's guide fields of that file's entry."""
    out = {}
    for f in guide.get("files", []):
        out[f["file"]] = {"label": guide["label"], "html": "readers-guide.html#" + GUIDE_ANCHOR[f["file"]],
                          "json": "readers-guide.json", "labelForm": f["labelForm"], "labels": len(f["labels"]),
                          "parts": f["parts"]}
    if sorted(out) != sorted(READ_FIRST):
        raise Fault("the reader's guide does not cover exactly the two read-first files")
    return out


def build(page, guide=None):
    guide = guide if guide is not None else json.loads(GUIDE.read_text())
    fields = guide_fields(guide)
    entries = [dict(top_block(page, "continuation-51"), volume="Continuation 51"),
               dict(top_block(page, "continuation-50"), volume="Continuation 50 (consolidated report after Continuation 49)")]
    entries += table_rows(page)
    names = [e["file"] for e in entries]
    if len(set(names)) != len(names):
        raise Fault("a file is listed twice")
    volumes = [{"file": e["file"], "volume": e["volume"], "title": e["title"], "pages": e["pages"], "bytes": e["bytes"],
                "sha256": e["sha256"], "link": e["file"], "readFirst": e["file"] in READ_FIRST, "citation": citation(e),
                **({"readersGuide": fields[e["file"]]} if e["file"] in fields else {})}
               for e in entries]
    return {
        "schema": SCHEMA,
        "label": LABEL,
        "source": "Generated from the Research volumes page, https://qpcpconjecture.github.io/qpcp-proofs/volumes.html, by scripts/volumes_index.py.",
        "links": "Each link is relative to this file's own URL.",
        "readFirst": "Read the two entries marked readFirst before the earlier volumes: the consolidated report after "
                     "Continuation 49 (session 50) and Continuation 51, the latest volume. The report is added beside "
                     "the earlier volumes, not a replacement for them, and does not recertify any earlier proof.",
        "citation": REQUEST + " Each entry's citation gives the fields, a plain-text form and a BibTeX form.",
        "readersGuide": "The two read-first entries carry readersGuide: a navigation aid; describes no result; the PDF is "
                        "authoritative. Its parts and sections give PDF page ranges; readers-guide.json maps the series' "
                        "internal labels (\"R 29\", \"B14\") to PDF pages.",
        "volumes": volumes,
    }


def render(page=None, guide=None):
    page = page if page is not None else (ROOT / "docs" / "volumes.html").read_text()
    return json.dumps(build(page, guide), indent=1, ensure_ascii=False) + "\n"


def main(argv):
    if len(argv) < 1 or argv[0] != "render":
        print(__doc__, file=sys.stderr)
        return 2
    try:
        out = render()
    except Fault as e:
        print(f"volumes_index: {e}", file=sys.stderr)
        return 1
    if "--write" in argv:
        OUT.write_text(out)
    else:
        sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
