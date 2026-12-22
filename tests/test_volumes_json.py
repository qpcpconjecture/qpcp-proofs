#!/usr/bin/env python3
"""The machine-readable volumes index, docs/volumes/index.json.

  1. It is generated: its bytes are exactly what scripts/volumes_index.py renders from docs/volumes.html, so it cannot
     be edited by hand without this suite failing.
  2. It carries the top-level label that these are unreviewed manuscripts, not machine-checked or externally refereed.
  3. Every entry matches its file: the SHA-256 and byte count are the file's, and the page count is the one recorded in
     the PDF's own page tree (the /Count of its root /Pages object, read from object streams where the file keeps it
     there). Each link resolves, relative to the index, to that file.
  4. The index and the page list the same volumes: the index's files are exactly the PDFs the volumes page links, and
     exactly the docs/volumes/*.pdf that Git tracks, each once.
  5. Entries that an archive manifest also records (the XVII–XLIX batch, the XLII supplement, Continuations 50 and 51)
     agree with it on SHA-256, size and page count.
  6. Exactly the consolidated report after Continuation 49 and Continuation 51 are marked readFirst.
  7. The Research page's archive block and START.md link the index, labelled "for agents".
  8. "Where to read first": the Research page's Start here block (before "What is unsolved") and START.md name the
     consolidated report after Continuation 49 and Continuation 51, with both links, both SHA-256 values (each the
     file's) and the label "unreviewed manuscript; not machine-checked or externally refereed".
  9. Nothing that builds the feed or a record reads the index: no script other than its generator, no workflow, no
     admission or research record and no step file names docs/volumes/index.json or the generator. (The single-volume
     tests except the index from their "names no volume" rule only on this condition and while it is generated.)
 10. Citations: every entry's citation names the project ("qpcp-proofs project") as author, the year, the entry's own
     title, file and SHA-256, the repository URL and the status "AI-generated manuscript, not peer reviewed and not
     machine-checked", in its fields and in both its plain-text and BibTeX forms; the year is each file's first-commit
     year when the history is available. The volumes page's "How to cite" block carries the request line and, as its
     worked example, exactly the Continuation 50 citation from the index.
 11. CITATION.cff names only the entity "qpcp-proofs project" (no personal name fields), gives the request line as
     its message, the repository URL, the year and the status of the volumes; neither of its titles contains "machine-checked", and
     both say the research volumes are unreviewed and AI-generated.
 12. Licence: beside the How to cite block the page states that no licence is stated for the volumes, that the
     repository's MIT License does not name them and that no other licence is given; the block asserts no licence for
     them, and CITATION.cff has no license field.
  Negative cases, on copies: a changed hash, a changed page count, a dropped entry, an extra entry, a hand edit to the
  index, a row dropped from the page, the label removed, a third readFirst entry, a missing "for agents" link, the
  read-first line moved out of Start here, a wrong hash in it, its label dropped, a page citation example with another
  hash, a citation without the status or with another file's hash, the request line dropped, a personal name in
  CITATION.cff and CITATION.cff without the status must each fail.
"""
import hashlib
import json
import re
import subprocess
import sys
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import volumes_index as vi  # noqa: E402

V = ROOT / "docs" / "volumes"
fails = 0


def check(desc, okay, detail=""):
    global fails
    fails += not okay
    print(f"  {'ok  ' if okay else 'FAIL'}  {desc}" + ("" if okay else f": {str(detail)[:400]}"))


PAT = (rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", rb"/Count\s+(\d+)[^>]*?/Type\s*/Pages\b")


def _counts(b):
    return [int(x) for p in PAT for x in re.findall(p, b)]


def pdf_pages(data):
    found = _counts(data)
    if not found:
        for m in re.finditer(rb"stream\r?\n", data):
            try:
                found += _counts(zlib.decompressobj().decompress(data[m.end():m.end() + 4_000_000]))
            except zlib.error:
                pass
    return max(found) if found else None


tracked = sorted(Path(p).name for p in subprocess.run(["git", "-C", str(ROOT), "ls-files", "docs/volumes/*.pdf"],
                                                         capture_output=True, text=True).stdout.split())
FILES = {name: (V / name).read_bytes() for name in tracked}
FACTS = {name: (hashlib.sha256(b).hexdigest(), len(b), pdf_pages(b)) for name, b in FILES.items()}
MANIFESTS = {}
for mf in ("batch-xvii-xlix-manifest.json", "batch-xvii-xlix-supplement-xlii.json", "supplement-continuation-50.json",
           "supplement-continuation-51.json"):
    for f in json.loads((V / mf).read_text())["files"]:
        MANIFESTS[f["file"]] = (f["sha256"], f["bytes"], f["pages"])
PAGE = (ROOT / "docs" / "volumes.html").read_text()
INDEX = (V / "index.json").read_text()
RESEARCH = (ROOT / "docs" / "research.html").read_text()
START = (ROOT / "START.md").read_text()
INDEX_URL = "https://qpcpconjecture.github.io/qpcp-proofs/volumes/index.json"


def problems(index_text, page, facts, tracked_names, research, start):
    out = []
    try:
        rendered = vi.render(page)
    except vi.Fault as e:
        return [f"1. the page cannot be rendered: {e}"]
    if index_text != rendered:
        out.append("1. index.json is not what scripts/volumes_index.py renders from the page")
    try:
        idx = json.loads(index_text)
    except ValueError:
        return out + ["index.json does not parse"]
    label = idx.get("label", "")
    if not ("Unreviewed manuscripts" in label and "not machine-checked or externally refereed" in label):
        out.append("2. the top-level label is missing")
    entries = idx.get("volumes", [])
    names = [e.get("file") for e in entries]
    for e in entries:
        f = facts.get(e.get("file"))
        if f is None:
            out.append(f"3. {e.get('file')}: no such tracked file")
            continue
        if (e.get("sha256"), e.get("bytes"), e.get("pages")) != f:
            out.append(f"3. {e['file']}: index says {(e.get('sha256'), e.get('bytes'), e.get('pages'))}, file is {f}")
        if e.get("link") != e["file"]:
            out.append(f"3. {e['file']}: the link does not resolve to the file beside the index")
        m = MANIFESTS.get(e["file"])
        if m and m != (e.get("sha256"), e.get("bytes"), e.get("pages")):
            out.append(f"5. {e['file']}: disagrees with its archive manifest")
    linked = set(re.findall(r'href="volumes/([^"#]+\.pdf)"', page))
    if len(names) != len(set(names)):
        out.append("4. a file is listed twice")
    if set(names) != linked:
        out.append(f"4. the index and the page list different volumes: {sorted(set(names) ^ linked)}")
    if set(names) != set(tracked_names):
        out.append(f"4. the index and the tracked PDFs differ: {sorted(set(names) ^ set(tracked_names))}")
    first = sorted(e["file"] for e in entries if e.get("readFirst"))
    if first != sorted(vi.READ_FIRST):
        out.append(f"6. readFirst marks {first}")
    archive = research[research.find('id="archive"'):]
    archive = archive[:archive.find("</section>")] if "</section>" in archive else archive[:3000]
    if not re.search(r'<a href="volumes/index\.json">[^<]*</a>[^<]{0,40}for agents|for agents[^<]{0,40}<a href="volumes/index\.json">',
                     archive):
        out.append("7. the Research page's archive block does not link the index for agents")
    if not re.search(re.escape(INDEX_URL) + r".{0,60}for agents|for agents.{0,60}" + re.escape(INDEX_URL), start):
        out.append("7. START.md does not link the index for agents")
    flat = lambda t: re.sub(r"\s+", " ", t)
    rf = re.search(r'<p id="read-first">(.*?)</p>', research, re.S)
    at = (research.find('id="start-here"'), research.find('id="read-first"'), research.find('id="unsolved"'))
    if not rf or not at[0] < at[1] < at[2]:
        out.append("8. the Research page has no read-first line inside Start here")
    for where, t, links in (("the Research page", flat(rf.group(1)) if rf else "", ['href="volumes/%s"' % f for f in vi.READ_FIRST]),
                            ("START.md", flat(start), ["https://qpcpconjecture.github.io/qpcp-proofs/volumes/" + f for f in vi.READ_FIRST])):
        if "Where to read first" not in t or "unreviewed manuscript; not machine-checked or externally refereed" not in t \
                or not all(l in t for l in links) or not all(facts[f][0] in t for f in vi.READ_FIRST):
            out.append(f"8. {where}: the read-first line lacks a link, a file's SHA-256 or the label")
    return out


real = problems(INDEX, PAGE, FACTS, tracked, RESEARCH, START)
print("The volumes index (docs/volumes/index.json)")
check("1-7. the committed index, the page, the files, the manifests and the two links agree", not real, real)
idx = json.loads(INDEX)
check("there are 45 entries, Continuation 51 first", len(idx["volumes"]) == len(tracked) == 45
      and idx["volumes"][0]["file"] == "qpcp_continuation_51.pdf", (len(idx["volumes"]), len(tracked)))
check("every page count was read from its file (none unreadable)", all(f[2] for f in FACTS.values()),
      [n for n, f in FACTS.items() if not f[2]])


def edited(fn):
    d = json.loads(INDEX)
    fn(d)
    return json.dumps(d, indent=1, ensure_ascii=False) + "\n"


first = idx["volumes"][0]
first_row = re.search(r'<tr id="vol-1" data-file="[^"]+">.*?</tr>\s*', PAGE, re.S).group(0)
NEG = [
    ("a changed hash", edited(lambda d: d["volumes"][3].update(sha256="0" * 64)), PAGE, FACTS, tracked, RESEARCH, START),
    ("a changed page count", edited(lambda d: d["volumes"][5].update(pages=d["volumes"][5]["pages"] + 1)), PAGE, FACTS,
     tracked, RESEARCH, START),
    ("a dropped entry", edited(lambda d: d["volumes"].pop(7)), PAGE, FACTS, tracked, RESEARCH, START),
    ("an extra entry", edited(lambda d: d["volumes"].append(dict(first, file="qpcp_continuation_99.pdf"))), PAGE, FACTS,
     tracked, RESEARCH, START),
    ("a hand edit (title)", edited(lambda d: d["volumes"][2].update(title="Proved")), PAGE, FACTS, tracked, RESEARCH, START),
    ("a row dropped from the page", INDEX, PAGE.replace(first_row, "", 1), FACTS, tracked, RESEARCH, START),
    ("the label removed", edited(lambda d: d.update(label="")), PAGE, FACTS, tracked, RESEARCH, START),
    ("a third readFirst entry", edited(lambda d: d["volumes"][4].update(readFirst=True)), PAGE, FACTS, tracked, RESEARCH,
     START),
    ("an untracked PDF beside the index", INDEX, PAGE, FACTS, tracked + ["stray.pdf"], RESEARCH, START),
    ("a file whose bytes changed", INDEX, PAGE, dict(FACTS, **{first["file"]: ("1" * 64, 1, 1)}), tracked, RESEARCH, START),
    ("no 'for agents' link on the Research page", INDEX, PAGE, FACTS, tracked,
     RESEARCH.replace('href="volumes/index.json"', 'href="volumes.html"'), START),
    ("no 'for agents' link in START.md", INDEX, PAGE, FACTS, tracked, RESEARCH, START.replace(INDEX_URL, "")),
    ("the read-first line moved below What is unsolved", INDEX, PAGE, FACTS, tracked,
     RESEARCH.replace('<p id="read-first">', '<p id="x">', 1).replace("</main>", '<p id="read-first">moved</p></main>', 1), START),
    ("a wrong hash in the read-first line", INDEX, PAGE, FACTS, tracked,
     RESEARCH.replace("8675258f386d58ba", "8675258f386d58bb", 1), START),
    ("the label dropped from START.md's read-first line", INDEX, PAGE, FACTS, tracked, RESEARCH,
     START.replace("Both: unreviewed manuscript; not machine-checked", "Both: manuscript; checked", 1)),
]
for desc, *args in NEG:
    check(f"negative: {desc} fails", bool(problems(*args)), "accepted")

READERS = re.compile(r"volumes/index\.json|(?<!test_)volumes_index\.py|import volumes_index|from volumes_index")


def readers(items):
    return [name for name, text in items if not name.endswith("scripts/volumes_index.py") and READERS.search(text)]


WATCH = [(str(p.relative_to(ROOT)), p.read_bytes().decode("utf-8", errors="replace"))
         for p in sorted({p for p in [ROOT / "steps.json", ROOT / "step-issues.json", *(ROOT / "scripts").glob("*"),
                                      *(ROOT / ".github").rglob("*"), *(ROOT / "admissions").rglob("*"),
                                      *(ROOT / "research").rglob("*")] if p.is_file()})]
r = readers(WATCH)
check("9. no feed builder, workflow, record or step file reads the index (only its generator names it)", not r, r)
check("negative: a script that reads the index fails",
      bool(readers(WATCH + [("scripts/build_feed_extra.py", "SRC = 'docs/volumes/index.json'\n")])), "accepted")
check("negative: a workflow that runs the generator fails",
      bool(readers(WATCH + [(".github/workflows/x.yml", "run: python3 scripts/volumes_index.py render --write\n")])), "accepted")

import html as _html


def citation_problems(index_text, page, cff):
    out = []
    idx = json.loads(index_text)
    for e in idx["volumes"]:
        c = e.get("citation") or {}
        want = {"author": vi.AUTHOR, "year": vi.YEAR, "title": e["title"], "file": e["file"], "sha256": e["sha256"],
                "url": vi.REPO_URL, "status": vi.STATUS}
        if any(c.get(k) != v for k, v in want.items()):
            out.append(f"10. {e['file']}: citation fields differ from the entry")
        for form in ("plain", "bibtex"):
            t = c.get(form, "").replace("\\_", "_")
            if not all(str(v) in t for v in (vi.AUTHOR, vi.YEAR, e["file"], e["sha256"], vi.REPO_URL, vi.STATUS)):
                out.append(f"10. {e['file']}: the {form} form lacks a field")
    c50 = next(e["citation"] for e in idx["volumes"] if e["file"] == "qpcp_continuation_50-consolidated.pdf")
    block = page[page.find('id="how-to-cite"'):]
    block = block[:block.find("<h2", 10)]
    pre = {k: _html.unescape(m) for k, m in re.findall(r'<pre id="cite-(plain|bibtex)">(.*?)</pre>', block, re.S)}
    if f'<p id="cite-request"><b>{vi.REQUEST}</b></p>' not in block or pre.get("plain") != c50["plain"] \
            or pre.get("bibtex") != c50["bibtex"] or 'href="volumes/index.json"' not in block:
        out.append("10. the page's How to cite block lacks the request line, or its example is not the index's Continuation 50 citation")
    if re.search(r"^\s*-?\s*(given-names|family-names|name-particle|orcid|email)\s*:", cff, re.M) \
            or re.findall(r'name:\s*"([^"]*)"', cff) != [vi.AUTHOR, vi.AUTHOR] \
            or f'message: "{vi.REQUEST}"' not in cff or f'"{vi.REPO_URL}"' not in cff \
            or f"year: {vi.YEAR}" not in cff \
            or "AI-generated manuscripts, not peer reviewed and not machine-checked" not in re.sub(r"\s+", " ", cff):
        out.append("11. CITATION.cff does not name only the project entity, or lacks the message, URL, year or status")
    titles = re.findall(r'^\s*title:\s*"([^"]*)"', cff, re.M)
    if len(titles) != 2 or any("machine-checked" in t or "unreviewed AI-generated research volumes" not in t for t in titles):
        out.append("11. a CITATION.cff title lets 'machine-checked' attach to the volumes, or omits that they are unreviewed")
    lic = re.search(r'<p id="cite-licence">(.*?)</p>', block, re.S)
    lic = re.sub(r"\s+", " ", lic.group(1)) if lic else ""
    if not ("No licence is stated for the research volumes." in lic and "does not name the files in docs/volumes/" in lic
            and "no other licence is given for them" in lic):
        out.append("12. the How to cite block does not state that no licence is given for the volumes")
    if re.search(r"(?i)licensed under|released under|CC[- ]BY|creative commons|are (also )?(covered|licensed) by", block) \
            or re.search(r"(?m)^license(-url)?\s*:", cff):
        out.append("12. a licence is asserted for the volumes on the page or in CITATION.cff")
    return out


CFF = (ROOT / "CITATION.cff").read_text()
cp = citation_problems(INDEX, PAGE, CFF)
check("10-11. every citation, the page's How to cite block and CITATION.cff", not cp, cp)
shallow = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "--is-shallow-repository"], capture_output=True,
                         text=True).stdout.strip() == "true"
if not shallow:
    years = {n: subprocess.run(["git", "-C", str(ROOT), "log", "--diff-filter=A", "--format=%ad", "--date=format:%Y", "--",
                                f"docs/volumes/{n}"], capture_output=True, text=True).stdout.split() for n in tracked}
    wrong = [n for n, y in years.items() if y and int(y[-1]) != vi.YEAR]
    check("10. the citation year is each file's first-commit year", not wrong, wrong)
else:
    print("  (shallow clone: the first-commit years are not compared here)")
for desc, args in (
        ("a page example with another hash", (INDEX, PAGE.replace("SHA-256 1bd267ba", "SHA-256 1bd267bb", 1), CFF)),
        ("an index citation without the status", (edited(lambda d: d["volumes"][6]["citation"].update(status="")), PAGE, CFF)),
        ("an index citation with another file's hash",
         (edited(lambda d: d["volumes"][6]["citation"].update(sha256=d["volumes"][7]["sha256"])), PAGE, CFF)),
        ("the request line dropped from the page", (INDEX, PAGE.replace('<p id="cite-request">', '<p id="x">', 1), CFF)),
        ("a personal name in CITATION.cff", (INDEX, PAGE, CFF.replace('  - name: "qpcp-proofs project"\n',
                                                                       '  - family-names: "Doe"\n    given-names: "A"\n', 1))),
        ("the licence statement dropped", (INDEX, PAGE.replace('<p id="cite-licence">', '<p id="x">', 1), CFF)),
        ("a licence asserted on the page", (INDEX, PAGE.replace("no other licence is given for them.",
                                                                 "no other licence is given for them. They are licensed under CC BY 4.0.", 1), CFF)),
        ("a license field in CITATION.cff", (INDEX, PAGE, CFF.replace("type: software\n", "type: software\nlicense: MIT\n", 1))),
        ("a CITATION.cff title that calls the project machine-checked",
         (INDEX, PAGE, CFF.replace("an open project on the quantum PCP conjecture", "machine-checked foundations for the quantum PCP conjecture", 1))),
        ("CITATION.cff without the status", (INDEX, PAGE, re.sub(r"not\s+machine-checked", "checked", CFF))),
):
    check(f"negative: {desc} fails", bool(citation_problems(*args)), "accepted")

print("ALL OK" if not fails else f"{fails} FAILED")
sys.exit(1 if fails else 0)
