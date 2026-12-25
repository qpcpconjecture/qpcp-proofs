#!/usr/bin/env python3
"""The frontier page, docs/frontier.html: the open question, the home page's research-series summary, bibliographic
links into the archive, and what you can do now.

    python3 -I tests/test_frontier_page.py

  1. Sources: every cited PDF is a tracked file; every SHA-256 shown on the page is the digest of the file it names
     (and, for the two manuscripts, the one their volumes-page block shows); every PDF page the page or its script
     links (#page=N) exists in the file's page tree.
  2. The objective in the home page's own words: the open-and-unresolved sentence, the precise question, the
     specification with its SHA-256, "QMA, reductions and the conjecture itself are not formalized", and the sentence
     that the supporting steps do not add up to a proof, with the step count equal to steps.json's.
  3. The research series: the label, its standing sentence and the three bullets exactly as the home page's status
     block has them now.
  4. "Further pages in the archive": exactly three plain bibliographic entries (file name, PDF page,
     SHA-256, "unreviewed manuscript"): Continuation 50 page 15, Continuation 51 pages 10 and 139.
  5. No quotation from a manuscript (no quotation marks in the page's text), none of the removed sections' headings
     or terms, no verdict word ("proved", "verified", "ruled out", "resolved") on manuscript material; no score,
     percentage, progress counter, tally or credit claim; no maintainer account, email address or local path; the
     standing label first.
  6. Links: every relative link names an existing page and, with a fragment, an id on it; no static absolute link;
     each pointer is a tracked PDF's page, named as file and page, under the label "related written material in
     unreviewed manuscripts; not project-verified Lean proofs", and is confirmed: S116's own source by its admission record, the others by
     the volumes page's published notes naming the step and that page; the home page's status block and the agents
     page link the page.
  7. The availability box: the page's own box function, run with site.js under node (or macOS's jsc) on feed
     fixtures, lists exactly the open, undisputed S steps with their issue links and pointers, follows the feed's
     statement-admission setting, and is unknown, listing nothing, when the data is stale or the verification record
     is not current; on the published feed (branch site-data), when this checkout has it, it agrees with the feed.
  8. Research tasks in the box: read from the board's own data (tasks/catalogue.json), in the board's words; never
     "open" or "prepared" unless that state says so; "not open" (state unknown) on anything unexpected, an
     unrecognised state such as prepared, held or stopped included, which is never shown as available. The note under
     the box says which source each part uses: the dated status feed with its freshness checks, and a separate
     snapshot of the board's catalogue.
  9. Narrow screens: a page-local style lets long hashes and filename links wrap (main .mono, main a
     { overflow-wrap: anywhere; }); site.css sets nothing that stops them wrapping; every displayed SHA-256 is whole.
  Negative cases, on in-memory copies, show that each check can fail.
"""

import calendar
import hashlib
import html
import json
import re
import shutil
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
PAGE = DOCS / "frontier.html"
fails = 0


def check(desc, okay, detail=""):
    global fails
    fails += not okay
    print(("  ok    " if okay else "  FAIL  ") + desc + ("" if okay or not detail else f": {detail}"))


def norm(s):
    return " ".join(html.unescape(s).split())


def text(s):
    s = s[:s.find("<script")] if "<script" in s else s
    return norm(re.sub(r"<[^>]+>", " ", s)).replace(" .", ".").replace(" ,", ",").replace("( ", "(").replace(" )", ")")


def tracked(path):
    return subprocess.run(["git", "-C", str(ROOT), "ls-files", "--error-unmatch", path], capture_output=True).returncode == 0


def steps_list():
    d = json.loads((ROOT / "steps.json").read_text())
    return d["steps"] if isinstance(d, dict) else d


C50, C51 = "qpcp_continuation_50-consolidated.pdf", "qpcp_continuation_51.pdf"
SHA_IDS = {"sha-promise": ("spec/promise.pdf", None), "sha-c50": ("volumes/" + C50, "continuation-50-sha256"),
           "sha-c51": ("volumes/" + C51, "continuation-51-sha256")}
NEXT = {(C50, 15), (C51, 10), (C51, 139)}
LABEL = ('<b>Research-series summary and archive links.</b> <span id="frontier-standing">Agent-written manuscripts; '
         "internal review reported; no specialist validation and no project proof verdict. Beyond the home page’s "
         "summary, this page describes no manuscript’s content. Availability is shown separately, in its own box "
         "below.</span>")
OPEN = "<b>The quantum PCP conjecture is open. This project has not resolved it.</b>"
NOT_FORMAL = "QMA, reductions and the conjecture itself are not formalized."
NOT_SUM = "supporting steps in this repository do not add up to a proof of the conjecture."
POINTER_LABEL = "related written material in unreviewed manuscripts; not project-verified Lean proofs"
NOW_NOTE = ('<p class="small sans muted" id="now-note">Proof-step and statement availability use the dated status feed and its '
            "freshness checks. Research-task status is a separate snapshot of the board’s catalogue. This page reserves "
            'nothing; check the relevant issue before requesting work. <a href="agents.html">Agents: start here</a>.</p>')
WRAP = "<style>main .mono, main a { overflow-wrap: anywhere; }</style>"
REMOVED = re.compile(r"reported obstructions?|candidate questions?|proposed (?:test|experiment)|\bobstructions?\b|"
                     r"next experiment|the report argues|what an outcome would mean|equivalent formulation|"
                     r"not assignable|open-question route|missing prerequisite|\bsummary:", re.I)
OLD_QUOTES = ("best fixed-local gap found in the series", "With checks spanning a growing number of sites",
              "Combining fixed locality and a constant gap", "cycle construction", "cheap trial",
              "eight-qubit checks", "decisive instruction", "two-group benchmark", "fresh-location swaps",
              "bounded-local transport", "hold the physical verifier fixed", "support bound independent of depth",
              "polynomial reduction for arbitrary initialized verification", "inverse-power bounds",
              "constant-relative-gap local Hamiltonian problem")
QUOTE_MARKS = re.compile(r"[“”„\"«»]")
FORBIDDEN_MS = re.compile(r"\bproved\b|\bverified\b|\bruled?\s+out\b|(?<!un)\bresolved\b", re.I)
FORBIDDEN_ALL = re.compile(r"(?<![\d/])\d{1,3}\s*/\s*100(?!\d)|\d\s*%|\bruled?\s+out\b|\bprogress\b|\btally\b|"
                           r"\bcredited to\b|\bearn(?:s|ed)? credit\b|\bscore(?:board)?\b|\bfleet\b", re.I)
PRIVATE_LOGINS = [m["login_at_review"].lower() for m in json.loads((ROOT / "maintainers.json").read_text())
                  if m.get("login_at_review")]


def pdf_pages(data):
    """The largest /Count of a /Type /Pages node, looking inside Flate streams when the page tree is compressed."""
    counts = [int(x) for x in re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", data)]
    if not counts:
        for m in re.finditer(rb"stream\r?\n", data):
            try:
                chunk = zlib.decompressobj().decompress(data[m.end():m.end() + 2_000_000])
            except zlib.error:
                continue
            counts += [int(x) for x in re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", chunk)]
            counts += [int(x) for x in re.findall(rb"/Count\s+(\d+)[^>]*?/Type\s*/Pages\b", chunk)]
    return max(counts) if counts else 0


def digest(rel):
    f = DOCS / rel
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None


def source_problems(page):
    out = []
    vol = (DOCS / "volumes.html").read_text()
    for sid, (rel, vid) in SHA_IDS.items():
        m = re.search(rf'<span class="mono" id="{sid}">([0-9a-f]{{64}})</span>', page)
        if not m or not tracked(f"docs/{rel}") or digest(rel) != m.group(1):
            out.append(f"the SHA-256 shown for {rel} is missing or not its digest")
        elif vid and f'id="{vid}">{m.group(1)}<' not in vol:
            out.append(f"the SHA-256 shown for {rel} differs from its volumes-page block")
    for m in re.finditer(r'<li id="link-[^"]+"><a href="(volumes/[^"#]+\.pdf)#page=\d+">[^<]*</a>, SHA-256 '
                         r'<span class="mono"[^>]*>([0-9a-f]{64})</span>', page):
        if digest(m.group(1)) != m.group(2):
            out.append(f"the SHA-256 in the entry for {m.group(1)} is not its digest")
    static = re.findall(r'href="((?:volumes|spec)/[^"#]+\.pdf)(?:#page=(\d+))?"', page)
    pointers = re.findall(r'\["(volumes/[^"#]+\.pdf)#page=(\d+)"', page)
    shown = {rel for rel, _ in SHA_IDS.values()}
    for rel, n in static + pointers:
        f = DOCS / rel
        if not f.is_file() or not tracked(f"docs/{rel}"):
            out.append(f"{rel} is not a tracked file")
        elif n and not (1 <= int(n) <= pdf_pages(f.read_bytes())):
            out.append(f"no PDF page {n} in {rel}")
    for rel, _ in static:
        if rel not in shown:
            out.append(f"a PDF linked in the page without its SHA-256: {rel}")
    return out


def home_parts(index):
    q = re.search(r'<p><b>The precise question\.</b>.*?</p>\s*<p>.*?</p>', index, re.S)
    box = index[index.find('<div class="note" id="status-research">'):]
    box = box[:box.find("</div>")]
    lbl = re.search(r'<p class="small sans" id="status-research-label">(.*?)</p>', box, re.S)
    items = re.search(r'<ul class="small sans" id="status-research-items">(.*?)</ul>', box, re.S)
    return (norm(q.group(0)) if q else None, norm(lbl.group(1)).replace('id="status-research-standing"', "") if lbl else None,
            [norm(b) for b in re.findall(r"<li>(.*?)</li>", items.group(1), re.S)] if items else None)


def section(page, start, end):
    i, j = page.find(f'id="{start}"'), page.find(f'id="{end}"')
    return page[i:j] if 0 <= i < j else ""


def content_problems(page, index, tasks=None):
    out = []
    i_label, i_h1, first_h2 = page.find('<div class="note" id="frontier-label">'), page.find("<h1>"), page.find("<h2")
    if not (0 <= i_h1 < i_label < first_h2) or LABEL not in page:
        out.append("the standing label is missing or not first")
    q, lbl, bullets = home_parts(index)
    if OPEN not in page or not q or q not in norm(page) or NOT_FORMAL not in text(page) or NOT_SUM not in text(page) \
            or 'is specified in <a href="spec/promise.pdf">spec/promise.pdf</a>' not in page:
        out.append("the objective is not in the home page's words, or the specification or not-a-proof sentence is missing")
    m = re.search(r'<span id="objective-step-count">(\d+)</span> supporting steps', page)
    if not m or int(m.group(1)) != len(steps_list()):
        out.append("the step count is not steps.json's")
    sb = re.search(r'<p class="small sans" id="series-label">(.*?)</p>\s*<ul class="small sans" id="series-items">(.*?)</ul>', page, re.S)
    if not sb or not lbl or norm(sb.group(1)).replace('id="series-standing"', "") != lbl or \
            [norm(b) for b in re.findall(r"<li>(.*?)</li>", sb.group(2), re.S)] != bullets or len(bullets) != 3:
        out.append("the research-series label and its three bullets are not exactly the home page's")
    entries = re.findall(r'<li id="link-[^"]+"><a href="volumes/([^"#]+\.pdf)#page=(\d+)">([^<]*)</a>, SHA-256 '
                         r'<span class="mono"[^>]*>[0-9a-f]{64}</span>, unreviewed manuscript\.</li>', page)
    lst = re.search(r'<ul class="small sans" id="next-steps-list">(.*?)</ul>', page, re.S)
    if not lst or lst.group(1).count("<li") != 3 or {(f, int(n)) for f, n, _ in entries} != NEXT or len(entries) != 3 \
            or any(t != f"{f}, PDF page {n}" for f, n, t in entries) \
            or '<h2 id="next-steps">Further pages in the archive</h2>' not in page:
        out.append("the next-steps list is not exactly three plain bibliographic entries")
    vis = text(page)
    if QUOTE_MARKS.search(vis):
        out.append(f"a quotation mark in the page: …{vis[max(0, QUOTE_MARKS.search(vis).start() - 40):QUOTE_MARKS.search(vis).end() + 40]}…")
    hit = REMOVED.search(vis) or next((x for x in OLD_QUOTES if x.lower() in vis.lower()), None)
    if hit:
        out.append(f"removed material is back: {hit if isinstance(hit, str) else hit.group(0)}")
    ms = text(section(page, "series", "now"))
    hit = FORBIDDEN_MS.search(ms)
    if hit or not ms:
        out.append(f"the manuscript sections say: {hit.group(0) if hit else '(missing)'}")
    hit = FORBIDDEN_ALL.search(vis)
    if hit:
        out.append(f"the page says: {hit.group(0)}")
    if any(x in page.lower() for x in PRIVATE_LOGINS) or re.search(r"[\w.+-]+@[\w-]+\.[\w.]+", vis) \
            or any(x in page for x in ("/Users/", "/home/", "/private/")):
        out.append("a maintainer account, an email address or a local path")
    if NOW_NOTE not in page:
        out.append("the note under the box does not name its two sources as agreed")
    if re.search(r"\bprepared\b", vis, re.I) or \
            '<span id="now-tasks-text">not open (state unknown until the board’s data has loaded).</span>' not in page:
        out.append("the research-task state is written into the page instead of read from the board's data")
    return out


def volume_note(vol, fname, n, sid):
    """True when the volumes page publishes a note naming the step and that PDF page for that file: its table row, or
    the section that links the file."""
    row = re.search(rf'<tr id="[^"]+" data-file="{re.escape(fname)}">(.*?)</tr>', vol, re.S)
    blocks = [row.group(1)] if row else []
    for m in re.finditer(r"<h2 id=\"[^\"]+\">", vol):
        end = vol.find("<h2", m.end())
        blk = vol[m.start():end if end > 0 else len(vol)]
        if f'href="volumes/{fname}"' in blk:
            blocks.append(blk)
    for b in blocks:
        for piece in re.findall(r"<(?:td|span|li)[^>]*>(.*?)</(?:td|span|li)>", b, re.S):
            t = norm(re.sub(r"<[^>]+>", " ", piece))
            if sid in t and f"PDF page {n}" in t:
                return True
    return False


def link_problems(page, index, agents):
    out = []
    body, script = page[:page.find("<script")], page[page.find("<script"):]
    for href in re.findall(r'href="([^"]+)"', body):
        if re.match(r"[a-z]+:", href) or href.startswith("//"):
            out.append(f"a static absolute link: {href}")
            continue
        target, _, frag = href.partition("#")
        target = target.partition("?")[0]
        f = DOCS / target if target else PAGE
        if not f.is_file():
            out.append(f"missing file: {href}")
        elif frag and target.endswith(".html") and f'id="{frag}"' not in f.read_text():
            out.append(f"missing id: {href}")
        elif frag and not target and f'id="{frag}"' not in page:
            out.append(f"missing id: {href}")
    vol = (DOCS / "volumes.html").read_text()
    titles = {s["id"]: s for s in steps_list()}
    for sid, bodyp in re.findall(r"\b(S\d{3}): \[(.*?)\]\]", script, re.S):
        rec = ROOT / "admissions" / f"{sid}.md"
        rec = rec.read_text() if rec.is_file() else ""
        own = 0
        for href, label in re.findall(r'\["([^"]+)", "([^"]+)"\]', bodyp + "]"):
            pm = re.fullmatch(r"volumes/([^#\"/]+\.pdf)#page=(\d+)", href)
            if not pm or label != f"{pm.group(1)}, PDF page {pm.group(2)}":
                out.append(f"{sid}: the pointer {href} is not given as file and PDF page")
                continue
            fname, n = pm.group(1), pm.group(2)
            src = re.search(r"\| Source \| (.*?), PDF page (\d+),.*?PDF SHA-256 `([0-9a-f]{64})`", rec)
            if src and src.group(2) == n and digest("volumes/" + fname) == src.group(3) and sid in titles \
                    and src.group(1) in titles[sid]["title"]:
                own += 1
            elif not volume_note(vol, fname, n, sid):
                out.append(f"{sid}: the pointer {fname}, PDF page {n} is neither its source nor a published note about it")
        if own != 1:
            out.append(f"{sid}: its own source is not among its pointers exactly once")
    if f'pointerLabel: " · {POINTER_LABEL}: "' not in script:
        out.append("the pointers are not labelled as related written material in unreviewed manuscripts; not project-verified Lean proofs")
    block = index[index.find('<section id="status-block"'):index.find("</section>")]
    if 'href="frontier.html"' not in block:
        out.append("the home page's status block does not link the page")
    if 'href="frontier.html"' not in agents[:agents.find("<script")]:
        out.append("the agents page does not link the page")
    return out


page, index, agents = PAGE.read_text(), (DOCS / "index.html").read_text(), (DOCS / "agents.html").read_text()
check("1. every cited PDF: tracked, its SHA-256 shown and matching, every linked PDF page present",
      not source_problems(page), source_problems(page))
check("2-5. objective and series in the home page's words, the bibliographic list, no quotation or removed material",
      not content_problems(page, index), content_problems(page, index))
check("6. links resolve; pointers confirmed and labelled; the home page and the agents page link the page",
      not link_problems(page, index, agents), link_problems(page, index, agents))

C50_SHA = "1bd267ba8d8a0302ed5dd49fc7c2fc89c1e827028b370d55bb4a5c16e8c74e65"
C51_SHA = "8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284"
for label, mutated in (
        ("a wrong SHA-256 in the specification line", page.replace("8f3e8f4a34c0c336", "8f3e8f4a34c0c337", 1)),
        ("a wrong SHA-256 in a list entry", page.replace(f'page 139</a>, SHA-256 <span class="mono">{C51_SHA}', f'page 139</a>, SHA-256 <span class="mono">{C50_SHA}', 1)),
        ("a PDF page beyond the file", page.replace(C51 + "#page=139", C51 + "#page=140", 1)),
        ("a pointer page beyond the file", page.replace("qpcp_continuation_23.pdf#page=16", "qpcp_continuation_23.pdf#page=999", 1)),
        ("a cited PDF without its SHA-256", page.replace("</main>", '<p><a href="volumes/qpcp_continuation_23.pdf">x</a></p></main>', 1))):
    check(f"negative: {label} fails", mutated != page and bool(source_problems(mutated)))
BULLET = "the series reports a gap that can come close to one"
for label, mutated, idx in (
        ("the label dropped", page.replace(LABEL, "<b>Research.</b>", 1), index),
        ("the objective reworded", page.replace("Are there fixed integers q, k ≥ 2", "Are there integers q, k ≥ 2", 1), index),
        ("the not-formalized sentence dropped", page.replace(NOT_FORMAL, "", 1), index),
        ("the not-a-proof sentence dropped", page.replace(NOT_SUM, "supporting steps are in this repository.", 1), index),
        ("a wrong step count", page.replace(f'<span id="objective-step-count">{len(steps_list())}</span>',
                                            f'<span id="objective-step-count">{len(steps_list()) - 1}</span>', 1), index),
        ("a series bullet reworded", page.replace(BULLET, "the series shows a gap that can come close to one", 1), index),
        ("the home page's bullets changed and this page not", page, index.replace(BULLET, "the series reports a gap near one", 1)),
        ("a fourth series bullet", page.replace("        itself.</li>\n    </ul>", "        itself.</li>\n      <li>More.</li>\n    </ul>", 1), index),
        ("the series label changed", page.replace("<b>Manuscripts: internal agent review reported;", "<b>Manuscripts: reviewed;", 1), index),
        ("a fourth list entry", page.replace('  </ul>\n\n  <h2 id="now">', '    <li id="link-x"><a href="volumes/qpcp_continuation_51.pdf#page=58">qpcp_continuation_51.pdf, PDF page 58</a>, SHA-256 <span class="mono">' + C51_SHA + '</span>, unreviewed manuscript.</li>\n  </ul>\n\n  <h2 id="now">', 1), index),
        ("a list entry described", page.replace("PDF page 15</a>, SHA-256", "PDF page 15</a> (the next test), SHA-256", 1), index),
        ("a list entry without 'unreviewed manuscript'", page.replace("unreviewed manuscript.</li>", "manuscript.</li>", 1), index),
        ("a quotation from a manuscript", page.replace("unreviewed manuscript.</li>", "unreviewed manuscript: “Keep a routed computation from stopping early.”</li>", 1), index),
        ("an unquoted old quotation", page.replace("unreviewed manuscript.</li>", "unreviewed manuscript; cycle construction.</li>", 1), index),
        ("the Reported obstructions heading back", page.replace('<h2 id="now">', '<h3>Reported obstructions</h3><h2 id="now">', 1), index),
        ("the Candidate questions heading back", page.replace('<h2 id="now">', '<h2>Candidate questions</h2><h2 id="now">', 1), index),
        ("'proposed test' back", page.replace("unreviewed manuscript.</li>", "unreviewed manuscript; proposed test.</li>", 1), index),
        ("the equivalent formulation sentence back", page.replace("unreviewed manuscript.</li>", "unreviewed manuscript. The manuscript reports an equivalent formulation.</li>", 1), index),
        ("'proved' on manuscript material", page.replace("unreviewed manuscript.</li>", "unreviewed manuscript, proved.</li>", 1), index),
        ("a progress counter", page.replace('<h2 id="now">', "<p>Progress: 3 of 5.</p><h2 id=\"now\">", 1), index),
        ("a score", page.replace("unreviewed manuscript.</li>", "unreviewed manuscript. Rated " + "8" + "8/1" + "00.</li>", 1), index),
        ("a credit claim", page.replace("Nothing on this page claims or confers credit.", "A success here is credited to its agent.", 1), index),
        ("a maintainer account", page.replace("</main>", f"<p>{PRIVATE_LOGINS[0] if PRIVATE_LOGINS else 'x@y.zz'}</p></main>", 1), index),
        ("an email address", page.replace("</main>", "<p>write to someone@example.org</p></main>", 1), index),
        ("the old heading back", page.replace("Further pages in the archive", "Where the manuscripts discuss next steps", 1), index),
        ("the old note back", page.replace(NOW_NOTE, '<p class="small sans muted" id="now-note">A snapshot of the site’s status data, dated when it loads, and unknown when that data is stale. It reserves nothing; a step’s issue is where a claim is decided. <a href="agents.html">Agents: start here</a>.</p>', 1), index),
        ("the task state hard-coded", page.replace('<span id="now-tasks-text">not open (state unknown until the board’s data has loaded).</span>', '<span id="now-tasks-text">prepared, not open.</span>', 1), index)):
    check(f"negative: {label} fails", (mutated, idx) != (page, index) and bool(content_problems(mutated, idx)))
for label, p2, i2, a2 in (
        ("a link to a missing id", page.replace('href="volumes.html#continuation-50"', 'href="volumes.html#no-such-id"', 1), index, agents),
        ("a link to a missing page", page.replace('href="tasks.html" id="now-tasks-link"', 'href="no-such.html" id="now-tasks-link"', 1), index, agents),
        ("a static absolute link", page.replace("</main>", '<a href="https://example.org/">x</a></main>', 1), index, agents),
        ("a pointer to an unrelated page", page.replace("qpcp_continuation_23.pdf#page=16\", \"qpcp_continuation_23.pdf, PDF page 16", "qpcp_continuation_23.pdf#page=17\", \"qpcp_continuation_23.pdf, PDF page 17", 1), index, agents),
        ("the source pointer on the wrong page", page.replace("agents.pdf#page=211\", \"quantum_pcp_research_volumes_I_VII_openai_agents.pdf, PDF page 211", "agents.pdf#page=212\", \"quantum_pcp_research_volumes_I_VII_openai_agents.pdf, PDF page 212", 1), index, agents),
        ("a pointer described", page.replace("\"qpcp_continuation_51.pdf, PDF page 58\"", "\"Continuation 51, its S116 overlap (PDF page 58)\"", 1), index, agents),
        ("a pointer called a proof", page.replace("; not project-verified Lean proofs: ", ": proofs: ", 1), index, agents),
        ("the old pointer label back", page.replace("; not project-verified Lean proofs: ", ", not proofs: ", 1), index, agents),
        ("the home-page link dropped", page, index.replace('href="frontier.html"', 'href="volumes.html"'), agents),
        ("the agents-page link dropped", page, index, agents.replace('href="frontier.html"', 'href="tasks.html"'))):
    check(f"negative: {label} fails", (p2, i2, a2) != (page, index, agents) and bool(link_problems(p2, i2, a2)))


def wrap_problems(page, css):
    out = []
    head = page[:page.find("</head>")]
    if head.count(WRAP) != 1 or head.find('<link rel="stylesheet" href="assets/site.css">') > head.find(WRAP):
        out.append("the page-local wrapping rule is missing, or comes before site.css")
    if re.search(r"(?:\.mono|(?<![\w-])a)\b[^{}]*\{[^}]*(?:white-space\s*:\s*(?:nowrap|pre)\b|overflow-wrap\s*:\s*normal|word-break\s*:\s*keep-all)", css):
        out.append("site.css stops hashes or links from wrapping")
    if re.search(r'style="[^"]*(?:nowrap|white-space)', page):
        out.append("an inline style stops wrapping")
    shown = re.findall(r'<span class="mono"[^>]*>([^<]*)</span>', page)
    hashes = [x for x in shown if re.fullmatch(r"[0-9a-f.…\s]+", x)]
    if len(hashes) != 5 or any(not re.fullmatch(r"[0-9a-f]{64}", x) for x in hashes):
        out.append("the five displayed SHA-256 values are not all whole")
    return out


CSS = (DOCS / "assets" / "site.css").read_text()
check("9. narrow screens: hashes and filename links can wrap; every displayed SHA-256 whole", not wrap_problems(page, CSS),
      wrap_problems(page, CSS))
for label, p2, c2 in (
        ("the wrapping rule dropped", page.replace(WRAP + "\n", "", 1), CSS),
        ("site.css forbidding wraps in .mono", page, CSS.replace(".mono { font-family:", ".mono { white-space: nowrap; font-family:", 1)),
        ("a truncated hash", page.replace("8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284</span>, unreviewed manuscript.</li>\n    <li id=\"link-c51-139\">",
                                          "8675258f…73284</span>, unreviewed manuscript.</li>\n    <li id=\"link-c51-139\">", 1), CSS),
        ("an inline nowrap", page.replace('<span class="mono" id="sha-c50">', '<span class="mono" style="white-space: nowrap" id="sha-c50">', 1), CSS)):
    check(f"negative: {label} fails", (p2, c2) != (page, CSS) and bool(wrap_problems(p2, c2)))

# 7 and 8: the page's own functions, with site.js, under a JavaScript runtime.
def runtime():
    for c in ("node", "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"):
        found = shutil.which(c) if "/" not in c else (c if Path(c).exists() else None)
        if found:
            return found
    return None


rt = runtime()
SITE = (DOCS / "assets" / "site.js").read_text()


def run_js(pg, expr, cases):
    first = re.search(r"<script>\n(// What the \"What you can do now\" box lists.*?)</script>", pg, re.S)
    harness = ("var window = {};\n" + SITE + "\n" + (first.group(1) if first else "") +
               "\nvar CASES = " + json.dumps([d for _, d in cases]) + ";\n"
               "var out = CASES.map(function (c) { return " + expr + "; });\n"
               "var s = JSON.stringify(out);\nif (typeof console !== 'undefined' && console.log) console.log(s); else print(s);\n")
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "harness.js"
        f.write_text(harness)
        r = subprocess.run([rt, str(f)], capture_output=True, text=True, timeout=60, cwd=tmp)
    try:
        return dict(zip([c for c, _ in cases], json.loads(r.stdout.strip().splitlines()[-1]))), r
    except Exception:
        return {}, r


COMMIT = "a" * 40
GEN = "2026-12-21T23:00:00Z"
NOW_MS = (calendar.timegm((2026, 12, 21, 23, 0, 0)) + 3600) * 1000
BOX = ("(function (r) { return { state: r.state, text: r.text, statements: r.statements, steps: r.steps.map(function (s) {"
       " return { id: s.id, url: s.url, n: s.pointers.length }; }) }; })(window.QPCP_FRONTIER.box(window.QPCP, c, NOW))")


def step(sid, status="open", **kw):
    return {"id": sid, "title": "Step " + sid, "status": status, "url": "https://example.invalid/issues/" + sid,
            **{"disputed": False, **kw}}


def fixture(steps, statements=False, **over):
    d = {"generatedAt": GEN, "steps": steps,
         "count": {"proved": sum(s["status"] == "proved" for s in steps), "refuted": 0, "pending": 0,
                   "claimed": sum(s["status"] == "claimed" for s in steps), "open": sum(s["status"] == "open" for s in steps),
                   "retired": 0, "disputed": sum(s.get("disputed") is True for s in steps), "proposals": 0},
         "verification": {"available": True, "commit": COMMIT, "current": True},
         "accepting": {"proofs": True, "refutations": True, "statements": statements}}
    d.update(over)
    return d


CASES = [
    ("S116 open, four proved", fixture([step("S116"), *[step(f"S1{n}", "proved") for n in (17, 18, 19, 20)]])),
    ("S116 proved too", fixture([step(f"S1{n}", "proved") for n in (16, 17, 18, 19, 20)])),
    ("a disputed open step", fixture([step("S116"), step("S121", disputed=True)])),
    ("a claimed step and a lemma", fixture([step("S116", "claimed"), step("L1")])),
    ("stale data", fixture([step("S116")], generatedAt="2026-12-19T00:00:00Z")),
    ("verification not current", fixture([step("S116")], verification={"available": True, "commit": COMMIT, "current": False})),
    ("statement admission enabled", fixture([step("S116")], statements=True)),
]
WANT = {
    "S116 open, four proved": ("open", ["S116"], 3, "not enabled"),
    "S116 proved too": ("none", [], 0, "not enabled"),
    "a disputed open step": ("open", ["S116"], 3, "not enabled"),
    "a claimed step and a lemma": ("open", [], 0, "not enabled"),
    "stale data": ("unknown", [], 0, ""),
    "verification not current": ("unknown", [], 0, ""),
    "statement admission enabled": ("open", ["S116"], 3, "is enabled"),
}


def box_problems(got):
    out = []
    for name, (state, ids, npt, stm) in WANT.items():
        g = got.get(name)
        if not g:
            out.append(f"{name}: no result")
            continue
        if g["state"] != state or [s["id"] for s in g["steps"]] != ids or any(s["n"] != npt for s in g["steps"]) \
                or (stm and stm not in g["statements"]) or (not stm and g["statements"]):
            out.append(f"{name}: got {g}")
        if state != "unknown" and "As observed in the status data at 2026-12-21 23:00 UTC" not in g["text"]:
            out.append(f"{name}: the snapshot is not dated")
        if state == "unknown" and not g["text"].startswith("Availability unknown"):
            out.append(f"{name}: unknown is not shown as unknown")
        if any(not s["url"].startswith("https://example.invalid/issues/") for s in g["steps"]):
            out.append(f"{name}: a step is listed without its issue link")
    return out


CAT = json.loads((ROOT / "tasks" / "catalogue.json").read_text())


def cat_with(activated, acts):
    return {**CAT, "activated": activated, "cards": [{**CAT["cards"][0], "activity": {**CAT["cards"][0]["activity"], "activation": a}}
                                                      for a in acts]}


TASK_CASES = [
    ("the committed catalogue", CAT),
    ("activated, two available and one claimed", cat_with(True, ["available", "available", "claimed", "not open"])),
    ("activated, nothing available yet", cat_with(True, ["not open", "not open"])),
    ("inactive, yet a card available", cat_with(False, ["available"])),
    ("an unknown activation value", cat_with(True, ["open"])),
    ("a prepared card", cat_with(True, ["prepared", "available"])),
    ("a held card", cat_with(True, ["held"])),
    ("a stopped card", cat_with(True, ["stopped", "claimed"])),
    ("an inactive catalogue with a prepared card", cat_with(False, ["prepared"])),
    ("no cards list", {**CAT, "cards": None}),
    ("nothing loaded", None),
]
POSITIVE_OPEN = re.compile(r"(?<!not )\bopen\b|\bprepared\b", re.I)


def task_problems(got):
    out = []
    want = {"the committed catalogue": ("not open", "not open (draft; nothing activated), as recorded in the board’s catalogue (version "
                                         f"{CAT['catalogueVersion']}, as of {CAT['asOf']})."),
            "activated, two available and one claimed": ("activated", "2 available, 1 claimed, 1 not open, "),
            "activated, nothing available yet": ("activated", "0 available, 0 claimed, 2 not open, ")}
    if CAT.get("activated") is not False:
        want.pop("the committed catalogue")
    for name, _ in TASK_CASES:
        g = got.get(name)
        if not g:
            out.append(f"{name}: no result")
            continue
        if POSITIVE_OPEN.search(g["text"]):
            out.append(f"{name}: says {POSITIVE_OPEN.search(g['text']).group(0)!r}: {g['text']}")
        if name in want:
            if g["state"] != want[name][0] or not g["text"].startswith(want[name][1]):
                out.append(f"{name}: got {g}")
        elif name != "the committed catalogue" and (g["state"] != "unknown" or not g["text"].startswith("not open (state unknown")):
            out.append(f"{name}: not the not-open fallback: {g}")
    return out


if rt is None:
    check("7. a JavaScript runtime (node, or macOS's jsc) is present to run the page's functions", False, "no node and no jsc")
else:
    expr = BOX.replace("NOW", str(NOW_MS))
    got, r = run_js(page, expr, CASES)
    check("7. the page's box function ran on every fixture", len(got) == len(CASES), (r.stderr or r.stdout)[-300:])
    check("7. the box lists exactly the open, undisputed S steps, follows the admission setting, and is unknown when stale",
          not box_problems(got), box_problems(got))
    for label, mutated in (
            ("disputed steps listed", page.replace('s.status === "open" && s.disputed === false', 's.status === "open"', 1)),
            ("claimed steps listed", page.replace('s.status === "open" && s.disputed', '(s.status === "open" || s.status === "claimed") && s.disputed', 1)),
            ("the staleness rule bypassed", page.replace('if (a.state === "unknown") return { state: "unknown"', 'if (false) return { state: "unknown"', 1)),
            ("the admission setting ignored", page.replace("statements: d.accepting.statements ?", "statements: false ?", 1)),
            ("the pointers dropped", page.replace("pointers: window.QPCP_FRONTIER.pointers[s.id] || []", "pointers: []", 1))):
        check(f"negative: the box with {label} fails", mutated != page and bool(box_problems(run_js(mutated, expr, CASES)[0])))
    feed = subprocess.run(["git", "-C", str(ROOT), "show", "origin/site-data:status.json"], capture_output=True)
    if feed.returncode != 0:
        check("7. the published feed is not in this checkout; the fixtures above stand for it", True)
    else:
        s = json.loads(feed.stdout)
        core = {"steps": s["steps"], "count": s["count"], "verification": s.get("verification") or {"available": False},
                "accepting": s.get("accepting"), "generatedAt": s.get("generated_at")}
        gen_ms = calendar.timegm(tuple(int(x) for x in re.findall(r"\d+", s["generated_at"])[:6]) + (0, 0, 0)) * 1000
        g = run_js(page, BOX.replace("NOW", str(gen_ms + 3600000)), [("feed", core)])[0].get("feed")
        want_ids = [x["id"] for x in s["steps"] if x["id"].startswith("S") and x["status"] == "open" and x.get("disputed") is False]
        v = s.get("verification") or {}
        live = v.get("available") is True and v.get("current") is True
        ok = g is not None and ((g["state"] == "unknown" and not g["steps"]) if not live else
                                ([x["id"] for x in g["steps"]] == want_ids and
                                 ("not enabled" in g["statements"]) == (s["accepting"]["statements"] is False)))
        check(f"7. on the published feed (generated {s['generated_at']}, verification current: {v.get('current')}), the box "
              f"agrees with it: {g and g['state']}, {[x['id'] for x in g['steps']] if g else None}", ok, g)
    gt = run_js(page, "window.QPCP_FRONTIER.tasks(c)", TASK_CASES)[0]
    check("8. research tasks: the board's own data in its own words; never 'open' or 'prepared' unless the state says so; "
          "'not open' when unknown", not task_problems(gt), task_problems(gt))
    for label, mutated in (
            ("a hard-coded 'prepared, open'", page.replace("tasks: function (cat) {", "tasks: function (cat) { return { state: \"not open\", text: \"prepared, open soon.\" };", 1)),
            ("the contradiction ignored", page.replace("if (n.available || n.claimed) return unknown;", "", 1)),
            ("an unknown activation value counted", page.replace("if (Object.prototype.hasOwnProperty.call(n, a)) n[a]++; else bad = true;", "n[a] = (n[a] || 0) + 1;", 1)),
            ("the board's wording replaced", page.replace('"not open (draft; nothing activated), "', '"inactive, "', 1))):
        check(f"negative: the tasks function with {label} fails",
              mutated != page and bool(task_problems(run_js(mutated, "window.QPCP_FRONTIER.tasks(c)", TASK_CASES)[0])))
    check("8. the page reads the task state from the board's data file (tasks/catalogue.json at main)",
          'Q.getJson(Q.raw + "tasks/catalogue.json")' in page and "window.QPCP_FRONTIER.tasks(null).text" in page)

print(f"\n{'passed' if not fails else 'FAILED'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
