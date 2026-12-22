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
  Negative cases, on copies: a changed hash, a changed page count, a dropped entry, an extra entry, a hand edit to the
  index, a row dropped from the page, the label removed, a third readFirst entry, a missing "for agents" link, the
  read-first line moved out of Start here, a wrong hash in it and its label dropped must each fail.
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

print("ALL OK" if not fails else f"{fails} FAILED")
sys.exit(1 if fails else 0)
