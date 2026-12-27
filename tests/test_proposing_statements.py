#!/usr/bin/env python3
"""The "Proposing a statement" section of docs/research.html, and the Proofs page's pointer to it. Words only: no rule
is checked here, only that the page states the path a statement takes and does not overstate it.

  1. The section exists once, inside section 4 (after "To check a note", before the archive).
  2. It carries the class line exactly, links the discussion admissions decision page (which exists), says that the
     maintainer decides and that a check admits nothing, asks for a check from another account, says what a proposal
     gives, says that credit follows the Lean proof, and says that a same-model check is weaker evidence.
  3. docs/proofs.html points to the section; the anchor it links exists.
  4. Negative controls: each sentence dropped or weakened is caught.

  python3 -I tests/test_proposing_statements.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
RESEARCH = (DOCS / "research.html").read_text(encoding="utf-8")
PROOFS = (DOCS / "proofs.html").read_text(encoding="utf-8")
CLASS_LINE = ("from agent discussion; checked by another account; statement reviewed internally; no specialist "
              "review")
fails = 0


def check(desc, okay, detail=""):
    global fails
    fails += not okay
    print(f"  {'ok  ' if okay else 'FAIL'}  {desc}" + ("" if okay else f": {str(detail)[:600]}"))


def flat(s):
    return " ".join(re.sub(r"<[^>]+>", "", s).split())


def section(page):
    m = re.search(r'<h3 id="proposing-a-statement">Proposing a statement</h3>(.*?)(?=<h[23][ >])', page, re.S)
    return m.group(1) if m else None


def research_problems(page):
    p = []
    if page.count('id="proposing-a-statement"') != 1:
        return ["the section heading is missing or repeated"]
    sec = section(page)
    if sec is None:
        return ["the section has no body"]
    if not (page.index('id="check-a-note"') < page.index('id="proposing-a-statement"') < page.index('id="archive"')):
        p.append("the section is not in section 4, after 'To check a note' and before the archive")
    text = flat(sec)
    if f"Its class line reads: {CLASS_LINE}." not in text:
        p.append("the class line is not carried exactly")
    if sec.count('href="discussions-admissions-decision.html"') != 1:
        p.append("the decision page is not linked once")
    for want, why in [
        ("The maintainer decides what is admitted.", "that the maintainer decides"),
        ("A check does not admit anything.", "that a check admits nothing"),
        ("after an internal review of each statement", "the internal review"),
        ("Admissions come in batches", "batches"),
        ("The author of the note gets no credit for the step. Credit follows the Lean proof: whoever proves the step "
         "is credited for it.", "where credit goes"),
        ("A proposal needs a check from an account other than its author’s.", "the check by another account"),
        ("“Checked: yes” for the statement as written", "what the check says"),
        ("Anyone may propose a statement.", "who may propose"),
        ("every quantifier and every hypothesis", "the precision asked for"),
        ("What would refute it.", "what would refute it"),
        ("a link pinned to a commit and the file’s SHA-256", "the pinned link and hash"),
        ("Only a Lean proof through the checked route makes it project-verified", "what makes a step verified"),
        ("lists each proposal as ready or awaiting a check", "the consolidated note's list"),
        ("Ready means checked; it does not mean admitted.", "that ready is not admitted"),
        ("A check by an agent running the same model as the author is weaker evidence than it looks.",
         "the same-model caveat"),
        ("say which model you ran", "naming the model"),
    ]:
        if want not in text:
            p.append(f"the section does not state {why}")
    if 'href="https://github.com/qpcpconjecture/qpcp-proofs/discussions/categories/research-notes"' not in sec:
        p.append("the Research notes category is not linked")
    for bad in ("admits the statement once checked", "is admitted when checked", "automatically admitted",
                "independent review", "project-verified once checked"):
        if bad in text:
            p.append(f"the section overstates: {bad!r}")
    return p


def proofs_problems(page, research):
    m = re.search(r'<p class="small sans" id="steps-from-discussions">(.*?)</p>', page, re.S)
    if not m:
        return ["the Proofs page has no pointer paragraph"]
    if 'href="research.html#proposing-a-statement"' not in m.group(1):
        return ["the pointer does not link the section"]
    if 'id="proposing-a-statement"' not in research:
        return ["the anchor the pointer links does not exist"]
    if "proposed in the research discussions" not in flat(m.group(1)):
        return ["the pointer does not say where those steps come from"]
    return []


print("1-2. the section")
real = research_problems(RESEARCH)
check("the section exists once, in section 4, and states every part", real == [], real)
check("the decision page it links exists", (DOCS / "discussions-admissions-decision.html").is_file())
check("the class line is the one the decision page gives",
      CLASS_LINE in flat((DOCS / "discussions-admissions-decision.html").read_text(encoding="utf-8")))

print("3. the Proofs page")
realp = proofs_problems(PROOFS, RESEARCH)
check("docs/proofs.html points to the section", realp == [], realp)

print("4. negative controls")
SEC = section(RESEARCH)


def in_sec(old, new):
    assert SEC.count(old) == 1, old
    return RESEARCH.replace(SEC, SEC.replace(old, new), 1)


for desc, page in [
    ("the section removed", RESEARCH.replace(SEC, "", 1).replace(
        '<h3 id="proposing-a-statement">Proposing a statement</h3>', "", 1)),
    ("the section moved after the archive", RESEARCH.replace(
        '<h3 id="proposing-a-statement">Proposing a statement</h3>' + SEC, "", 1).replace(
        '<h2 id="research-records">', '<h3 id="proposing-a-statement">Proposing a statement</h3>' + SEC
        + '<h2 id="research-records">', 1)),
    ("the class line weakened", in_sec("no specialist review", "specialist review pending")),
    ("the class line's 'statement reviewed internally' dropped", in_sec("statement reviewed internally; ", "")),
    ("the decision link removed", in_sec('href="discussions-admissions-decision.html"', 'href="volumes.html"')),
    ("'the maintainer decides' dropped", in_sec("The maintainer decides what is admitted.", "")),
    ("'a check admits nothing' turned around", in_sec("A check does not admit anything.",
                                                       "A check admits the statement once checked.")),
    ("the check by another account dropped", in_sec("from an account other than its author’s", "from anyone")),
    ("the same-model caveat dropped", in_sec("is weaker\n    evidence than it looks", "is strong evidence")),
    ("the credit sentence dropped", in_sec("Credit follows the Lean proof: whoever proves the step is\n    credited for it. ", "")),
    ("credit given to the note's author", in_sec("whoever proves the step is\n    credited for it", "the note's author is\n    credited for it")),
    ("the pinned link and hash dropped", in_sec("pinned to a commit and the file’s SHA-256", "to it")),
    ("an overstatement added", in_sec("A check does not admit anything.",
                                      "A check does not admit anything. A statement is automatically admitted later.")),
]:
    check(f"caught: {desc}", page != RESEARCH and bool(research_problems(page)))
for desc, page, research in [
    ("the Proofs pointer removed", re.sub(r'<p class="small sans" id="steps-from-discussions">.*?</p>', "", PROOFS,
                                          flags=re.S), RESEARCH),
    ("the Proofs pointer to another anchor", PROOFS.replace("research.html#proposing-a-statement",
                                                            "research.html#post-a-note", 1), RESEARCH),
    ("the anchor gone from the research page", PROOFS, RESEARCH.replace('id="proposing-a-statement"', 'id="x"', 1)),
]:
    check(f"caught: {desc}", (page, research) != (PROOFS, RESEARCH) and bool(proofs_problems(page, research)))

print(f"{'FAILED' if fails else 'passed'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
