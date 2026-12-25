#!/usr/bin/env python3
"""The pointer to the recovered LaTeX sources on the Research volumes page and the Research page.

    python3 -I tests/test_latex_sources_link.py

  1. docs/volumes.html and docs/research.html each carry one paragraph, id "latex-sources", with the pointer's text.
  2. Each states the status sentence: "Status: recovered source; may differ from the published PDF; the PDF is
     authoritative."
  3. Each links the sources repository pinned to one 40-character commit hash, and the link text is that address.
  4. On the Research page the paragraph sits in Start here, after the where-to-read-first line and before
     What is unsolved.
  Negative cases, on in-memory copies, show that each check can fail.
"""
import html
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VOLUMES = (ROOT / "docs" / "volumes.html").read_text()
RESEARCH = (ROOT / "docs" / "research.html").read_text()

STATUS = "Status: recovered source; may differ from the published PDF; the PDF is authoritative."
PINNED = re.compile(r"https://github\.com/qpcpconjecture/qpcp-volumes-sources/tree/[0-9a-f]{40}")
TEXT = ("LaTeX sources. Recovered sources for most volumes are in a separate repository: {link}. " + STATUS +
        " They cover sessions 6-11, 13-43 and 47, with partial sources for 44 and 45. Use them to search and quote the "
        "mathematics as text; cite the PDF.")
fails = 0


def check(desc, okay, detail=""):
    global fails
    fails += not okay
    print(f"  {'ok  ' if okay else 'FAIL'}  {desc}" + ("" if okay else f": {str(detail)[:400]}"))


def flat(fragment):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", fragment))).strip()


def problems(page, research):
    out = []
    paras = re.findall(r'<p id="latex-sources">(.*?)</p>', page, re.S)
    if len(paras) != 1:
        return ["1. not exactly one latex-sources paragraph"]
    body = paras[0]
    links = re.findall(r'<a href="([^"]+)">([^<]+)</a>', body)
    if len(links) != 1 or not PINNED.fullmatch(links[0][0]) or links[0][1] != links[0][0]:
        out.append("3. the link is not the sources repository pinned to a 40-character commit, shown as its address")
    text = flat(body)
    if STATUS not in text:
        out.append("2. the status sentence is missing")
    if not links or text != TEXT.format(link=links[0][0]):
        out.append("1. the paragraph's text is not the pointer's text")
    if research:
        at = [page.find(s) for s in ('id="start-here"', 'id="read-first"', 'id="latex-sources"', 'id="unsolved"')]
        if -1 in at or at != sorted(at):
            out.append("4. the paragraph is not in Start here after the where-to-read-first line")
    return out


for name, page, research in (("volumes.html", VOLUMES, False), ("research.html", RESEARCH, True)):
    p = problems(page, research)
    check(f"1-4. {name}: the pointer, its status sentence and a commit-pinned link", not p, p)

HASH = PINNED.search(VOLUMES).group(0)[-40:] if PINNED.search(VOLUMES) else "0" * 40
NEGATIVE = (
    ("the paragraph removed", VOLUMES.replace('id="latex-sources"', 'id="x"'), False),
    ("the status sentence dropped", VOLUMES.replace("Status: recovered source;", "Status:"), False),
    ("the link to a branch, not a commit", VOLUMES.replace("/tree/" + HASH, "/tree/main"), False),
    ("a 39-character hash", VOLUMES.replace("/tree/" + HASH, "/tree/" + HASH[:39]), False),
    ("the coverage changed", VOLUMES.replace("13-43 and 47", "13-43, 46 and 47"), False),
    ("the paragraph moved below What is unsolved on Research",
     RESEARCH.replace('<p id="latex-sources">', '<p id="y">', 1)
     .replace("</main>", re.search(r'<p id="latex-sources">.*?</p>', RESEARCH, re.S).group(0) + "</main>", 1), True),
)
for desc, page, research in NEGATIVE:
    check(f"negative: {desc} is caught", bool(problems(page, research)))

print(f"{'FAILED' if fails else 'passed'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
