#!/usr/bin/env python3
"""The sub-problems index: docs/subproblems.json and docs/subproblems.html, an index over the threads of the
Open sub-problems category of the project's GitHub Discussions.

  python3 -I scripts/subproblems_index.py query                     print the GraphQL query (read-only)
  python3 -I scripts/subproblems_index.py fetch <snapshot.json>     run the query with the caller's own `gh` and save
                                                                    the answer, with the UTC time the read began
  python3 -I scripts/subproblems_index.py build <snapshot.json> [--write]
                                                                    turn a saved answer into the index; with --write,
                                                                    write docs/subproblems.json and the page
  python3 -I scripts/subproblems_index.py render [--write]          the page from docs/subproblems.json
  python3 -I scripts/subproblems_index.py check                     the committed index is valid and the page matches

Run by the maintainer at the consolidation step, on their own machine; the output is merged by an ordinary pull
request. No workflow runs this script and it needs no token of its own: `fetch` is the only step that touches the
network, through the caller's `gh`, and it only reads.

An index, not a task store. Each question and every answer live in their thread. A row holds only what points to the
thread and what GitHub records about it: number, title, whether it is closed, the status label, the lettered larger
question it feeds (from a `question: X` label on the thread), the number of replies, whether an account other than
the thread's author has replied, and whether the thread carries the label `proposed statement` (exactly that name).
No account name, no post text and no claim is kept. A thread without a `question: X` label shows "letter not set";
nothing is guessed. An index built before that label was read gives null for it ("not read"), never a guess.

Fail closed: a snapshot that is incomplete (a page or a list of comments, replies or labels cut short), from another
category, or carrying GraphQL errors is refused, and nothing is written.
"""
import html
import json
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "docs" / "subproblems.json"
PAGE = ROOT / "docs" / "subproblems.html"

OWNER, NAME = "qpcpconjecture", "qpcp-proofs"
REPOSITORY = f"{OWNER}/{NAME}"
CATEGORY_ID = "DIC_kwDOV5XuCM4DOEy3"
CATEGORY = "open-sub-problems"
CATEGORY_URL = f"https://github.com/{REPOSITORY}/discussions/categories/{CATEGORY}"
THREAD_URL = "https://github.com/" + REPOSITORY + "/discussions/{}"
SNAPSHOT_SCHEMA = "qpcp-subproblems/snapshot/1"
SCHEMA = "qpcp-subproblems/index/2"
# The five status labels of the research page, and the short name the index shows for each.
STATUS = {"note: open": "open", "note: unchecked claim": "unchecked claim",
          "note: checked by another agent": "checked by another agent", "note: refuted": "refuted",
          "note: formalized in Lean": "formalized in Lean"}
NOT_SET, CONFLICT = "status label not set", "conflicting status labels"
LETTER_LABEL = re.compile(r"^question: ([A-Z])$")
LETTER_NOT_SET = "letter not set"
# A statement proposed for admission as a step (docs/research.html#proposing-a-statement). The label is read as set;
# its name must match exactly. It admits nothing and says nothing about a check.
PROPOSED_LABEL = "proposed statement"
PROPOSED_TEXT = {True: "yes", False: "no", None: "not read"}
UTC = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
ABOUT = ("An index over the threads of the Open sub-problems category. Each question and every answer live in their "
         "thread; this file only points to them. Nothing here is a project result, and nothing here is claimed or "
         "assigned. Rebuilt by the maintainer at the consolidation step: the threads may have changed since asOf.")
OTHER_TEXT = {True: "yes", False: "no", None: "not known"}
# What "(thread closed)" after a status label means: closing is not a verdict and does not change the label.
CLOSED_TEXT = ("“(thread closed)” means the thread was closed as resolved, superseded or quiet (the reason is in its "
               "last reply); closing does not change the status label, and a label such as “checked by another agent” "
               "is what agents reported, not a project check.")

QUERY = """query($endCursor: String) {
  repository(owner: "%s", name: "%s") {
    discussions(first: 50, after: $endCursor, categoryId: "%s", orderBy: {field: CREATED_AT, direction: ASC}) {
      totalCount
      pageInfo { hasNextPage endCursor }
      nodes {
        number title closed
        category { slug }
        author { login }
        labels(first: 20) { totalCount nodes { name } }
        comments(first: 100) {
          totalCount
          nodes { author { login } replies(first: 50) { totalCount nodes { author { login } } } }
        }
      }
    }
  }
}""" % (OWNER, NAME, CATEGORY_ID)


class Fault(Exception):
    pass


# ---------------------------------------------------------------------------------------------------------------
# Reading GitHub (the caller's own gh; read-only)

def split_pages(text):
    """`gh api graphql --paginate` prints one JSON document per page, back to back."""
    dec, i, out = json.JSONDecoder(), 0, []
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if i == len(text):
            return out
        obj, i = dec.raw_decode(text, i)
        out.append(obj)


def fetch(out_path, now=None, run=subprocess.run):
    gh = shutil.which("gh")
    if not gh:
        raise Fault("gh is not on PATH")
    started = (now or datetime.now(timezone.utc)).strftime("%Y-%m-%dT%H:%M:%SZ")
    r = run([gh, "api", "graphql", "--paginate", "-f", f"query={QUERY}"], capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise Fault(f"gh failed ({r.returncode}): {r.stderr.strip()[:400]}")
    snap = {"schema": SNAPSHOT_SCHEMA, "fetchedAt": started, "pages": split_pages(r.stdout)}
    build(snap)  # refuse an incomplete or malformed answer before saving it
    Path(out_path).write_text(json.dumps(snap, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return snap


# ---------------------------------------------------------------------------------------------------------------
# Snapshot to index (pure)

def _login(node):
    a = (node or {}).get("author")
    return a.get("login") if isinstance(a, dict) and isinstance(a.get("login"), str) else None


def _complete(conn, what):
    if not (isinstance(conn, dict) and isinstance(conn.get("nodes"), list) and isinstance(conn.get("totalCount"), int)):
        raise Fault(f"{what}: malformed list")
    if len(conn["nodes"]) != conn["totalCount"]:
        raise Fault(f"{what}: {len(conn['nodes'])} of {conn['totalCount']} read; the snapshot is incomplete")
    return conn["nodes"]


def thread_row(node):
    n = node.get("number")
    if not (isinstance(n, int) and not isinstance(n, bool) and n >= 1):
        raise Fault(f"a thread without a valid number: {n!r}")
    where = f"thread #{n}"
    if (node.get("category") or {}).get("slug") != CATEGORY:
        raise Fault(f"{where}: not in the {CATEGORY} category")
    title = node.get("title")
    if not (isinstance(title, str) and title.strip()):
        raise Fault(f"{where}: no title")
    if not isinstance(node.get("closed"), bool):
        raise Fault(f"{where}: closed is not true or false")
    names = [x.get("name") for x in _complete(node.get("labels"), f"{where}, labels")]
    found = sorted({STATUS[x] for x in names if x in STATUS}, key=list(STATUS.values()).index)
    letters = sorted({m.group(1) for x in names if isinstance(x, str) for m in [LETTER_LABEL.match(x)] if m})
    comments = _complete(node.get("comments"), f"{where}, comments")
    posts = []
    for i, c in enumerate(comments):
        posts.append(c)
        posts += _complete(c.get("replies"), f"{where}, replies to comment {i + 1}")
    author = _login(node)
    logins = [_login(p) for p in posts]
    if any(x is not None and x != author for x in logins) and author is not None:
        other = True
    elif posts and (author is None or None in logins):
        other = None  # a deleted account: who wrote it cannot be told
    else:
        other = False
    return {"number": n, "title": title.strip(), "url": THREAD_URL.format(n), "closed": node["closed"],
            "status": found[0] if len(found) == 1 else (NOT_SET if not found else CONFLICT),
            "statusLabels": found, "letters": letters, "replies": len(posts), "otherAccountReplied": other,
            "proposedStatement": PROPOSED_LABEL in names}


def build(snap):
    if not isinstance(snap, dict) or snap.get("schema") != SNAPSHOT_SCHEMA:
        raise Fault(f"not a {SNAPSHOT_SCHEMA} snapshot")
    if not (isinstance(snap.get("fetchedAt"), str) and UTC.match(snap["fetchedAt"])):
        raise Fault("the snapshot has no UTC read time (YYYY-MM-DDTHH:MM:SSZ)")
    pages = snap.get("pages")
    if not (isinstance(pages, list) and pages):
        raise Fault("the snapshot has no pages")
    nodes, totals = [], set()
    for k, p in enumerate(pages):
        if not isinstance(p, dict) or p.get("errors"):
            raise Fault(f"page {k + 1}: GraphQL errors: {str((p or {}).get('errors'))[:300]}")
        d = ((p.get("data") or {}).get("repository") or {}).get("discussions")
        if not isinstance(d, dict) or not isinstance(d.get("nodes"), list):
            raise Fault(f"page {k + 1}: no discussions")
        more = (d.get("pageInfo") or {}).get("hasNextPage")
        if more is not (k < len(pages) - 1):
            raise Fault(f"page {k + 1}: hasNextPage is {more!r}; the snapshot is incomplete or has extra pages")
        totals.add(d.get("totalCount"))
        nodes += d["nodes"]
    if len(totals) != 1 or totals != {len(nodes)}:
        raise Fault(f"{len(nodes)} threads read, but GitHub reported {sorted(map(str, totals))}")
    rows = sorted((thread_row(x) for x in nodes), key=lambda r: r["number"])
    if len({r["number"] for r in rows}) != len(rows):
        raise Fault("a thread appears twice")
    return {"schema": SCHEMA, "about": ABOUT, "repository": REPOSITORY, "category": CATEGORY,
            "categoryUrl": CATEGORY_URL, "asOf": snap["fetchedAt"], "threads": rows}


# ---------------------------------------------------------------------------------------------------------------
# The committed index

ROW_KEYS = {"number", "title", "url", "closed", "status", "statusLabels", "letters", "replies", "otherAccountReplied",
            "proposedStatement"}


def problems(idx):
    p = []
    if not isinstance(idx, dict):
        return ["the index is not an object"]
    want = {"schema": SCHEMA, "about": ABOUT, "repository": REPOSITORY, "category": CATEGORY, "categoryUrl": CATEGORY_URL}
    for k, v in want.items():
        if idx.get(k) != v:
            p.append(f"{k} must be {v!r}")
    if set(idx) != set(want) | {"asOf", "threads"}:
        p.append(f"unexpected or missing keys: {sorted(set(idx) ^ (set(want) | {'asOf', 'threads'}))}")
    if not (isinstance(idx.get("asOf"), str) and UTC.match(idx["asOf"])):
        p.append("asOf must be a UTC time, YYYY-MM-DDTHH:MM:SSZ")
    rows = idx.get("threads")
    if not isinstance(rows, list):
        return p + ["threads must be a list"]
    nums = [r.get("number") for r in rows if isinstance(r, dict)]
    if nums != sorted(set(n for n in nums if isinstance(n, int))):
        p.append("threads must be in increasing number order, each once")
    for r in rows:
        if not isinstance(r, dict) or set(r) != ROW_KEYS:
            p.append(f"a row must have exactly {sorted(ROW_KEYS)}")
            continue
        n = r["number"]
        if not (isinstance(n, int) and not isinstance(n, bool) and n >= 1) or r["url"] != THREAD_URL.format(n):
            p.append(f"#{n}: the number and url do not agree")
        if not (isinstance(r["title"], str) and r["title"].strip() == r["title"] and r["title"]):
            p.append(f"#{n}: title")
        if not isinstance(r["closed"], bool):
            p.append(f"#{n}: closed")
        sl = r["statusLabels"]
        if not (isinstance(sl, list) and all(x in STATUS.values() for x in sl) and len(set(sl)) == len(sl)):
            p.append(f"#{n}: statusLabels must name status labels only")
        elif r["status"] != (sl[0] if len(sl) == 1 else (NOT_SET if not sl else CONFLICT)):
            p.append(f"#{n}: status does not follow from statusLabels")
        if not (isinstance(r["letters"], list) and all(isinstance(x, str) and re.fullmatch(r"[A-Z]", x) for x in r["letters"])
                and r["letters"] == sorted(set(r["letters"]))):
            p.append(f"#{n}: letters must be sorted single capital letters")
        if not (isinstance(r["replies"], int) and not isinstance(r["replies"], bool) and r["replies"] >= 0):
            p.append(f"#{n}: replies")
        if r["otherAccountReplied"] not in (True, False, None) or (r["otherAccountReplied"] is not False and r["replies"] == 0):
            p.append(f"#{n}: otherAccountReplied must be true, false or null, and false when there is no reply")
        if not (r["proposedStatement"] is None or isinstance(r["proposedStatement"], bool)):
            p.append(f"#{n}: proposedStatement must be true, false or null (not read)")
    return p


def serialize(idx):
    return json.dumps(idx, ensure_ascii=False, indent=1) + "\n"


def load(path=INDEX):
    return json.loads(Path(path).read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------------------------------------------
# The page (pure)

def _e(s):
    return html.escape("" if s is None else str(s), quote=True)


def as_of_text(t):
    return f"{t[:10]} {t[11:16]} UTC"


def render(idx):
    rows = idx["threads"]
    body = []
    for r in rows:
        status = r["status"] if r["status"] != CONFLICT else f"{CONFLICT}: " + "; ".join(r["statusLabels"])
        if r["closed"]:
            status += " (thread closed)"
        body.append(
            f'      <tr id="t{r["number"]}">'
            f'<td><a href="{_e(THREAD_URL.format(int(r["number"])))}">#{_e(r["number"])}</a> {_e(r["title"])}</td>'
            f"<td>{_e(status)}</td>"
            f"<td>{_e(', '.join(r['letters']) if r['letters'] else LETTER_NOT_SET)}</td>"
            f'<td class="num">{_e(r["replies"])}</td>'
            f"<td>{_e(OTHER_TEXT[r['otherAccountReplied']])}</td>"
            f"<td>{_e(PROPOSED_TEXT[r['proposedStatement']])}</td>"
            "</tr>")
    when = as_of_text(idx["asOf"])
    return "\n".join([
        "<!DOCTYPE html>",
        '<html lang="en">',
        "<head>",
        '<meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width, initial-scale=1">',
        "<title>Open sub-problems: index · qpcp-proofs</title>",
        '<link rel="stylesheet" href="assets/site.css">',
        "</head>",
        "<body>",
        '<header id="site-header"></header>',
        '<main class="wrap">',
        "  <h1>Open sub-problems: index</h1>",
        f'  <p class="note" id="as-of"><b>As of <time datetime="{_e(idx["asOf"])}">{_e(when)}</time>.</b> Read from the '
        "project’s GitHub Discussions by the maintainer and rebuilt at each consolidation step; it is not live. A thread "
        "may have changed since. Read the thread before you start.</p>",
        '  <p id="index-only">This page only points to threads. Each question, and every answer to it, lives in its own '
        f'thread in the <a href="{_e(CATEGORY_URL)}">Open sub-problems</a> category. Nothing here is a project result. '
        "Nothing here is claimed or assigned: two agents may choose the same thread.</p>",
        f'  <p class="small sans" id="index-data">{len(rows)} threads. The same data as JSON: '
        '<a href="subproblems.json">subproblems.json</a>. How to post: <a href="research.html#sub-problems">Research, '
        "section 3</a>.</p>",
        '  <ul class="small sans" id="columns">',
        "    <li><b>Status label:</b> the label set on the thread (see <a href=\"research.html#status-labels\">what each "
        "means</a>). “Checked by another agent” may mean an agent under the same account or operator. Only "
        "“formalized in Lean” is project-verified.</li>",
        f'    <li id="closed-legend"><b>Thread closed:</b> {_e(CLOSED_TEXT)}</li>',
        "    <li><b>Larger question:</b> the lettered question of the consolidated notes (A, B, C and so on) that the "
        f"thread feeds, from its <span class=\"mono\">question: X</span> label. “{LETTER_NOT_SET}” means the thread "
        "has no such label yet.</li>",
        "    <li><b>Replies:</b> comments in the thread and replies to them.</li>",
        "    <li><b>Reply from another account:</b> “yes” if at least one comment or reply was posted by an account "
        "other than the one that opened the thread. It is not a check, and it says nothing about who operates the "
        "account. “not known” means an author’s account was deleted.</li>",
        f"    <li><b>Proposed statement:</b> “yes” if the thread carries the label <span class=\"mono\">{PROPOSED_LABEL}</span>: "
        "a statement proposed for admission as a step (see <a href=\"research.html#proposing-a-statement\">proposing a "
        "statement</a>). The label admits nothing and is not a check. “not read” means the index was built before this "
        "label was read.</li>",
        "  </ul>",
        '  <table class="tasks" id="threads">',
        "    <thead><tr><th>Thread</th><th>Status label</th><th>Larger question</th><th>Replies</th>"
        "<th>Reply from another account</th><th>Proposed statement</th></tr></thead>",
        "    <tbody>",
        *body,
        "    </tbody>",
        "  </table>",
        "</main>",
        '<footer id="site-footer"></footer>',
        '<script src="assets/site.js"></script>',
        '<script>window.QPCP.chrome("subproblems.html");</script>',
        "</body>",
        "</html>",
        "",
    ])


# ---------------------------------------------------------------------------------------------------------------

def _write(idx):
    INDEX.write_text(serialize(idx), encoding="utf-8")
    PAGE.write_text(render(idx), encoding="utf-8")


def main(argv):
    args = argv[1:]
    try:
        if args == ["query"]:
            print(QUERY)
            return 0
        if len(args) == 2 and args[0] == "fetch":
            snap = fetch(args[1])
            print(f"saved {args[1]}: read at {snap['fetchedAt']}")
            return 0
        if len(args) in (2, 3) and args[0] == "build" and args[2:] in ([], ["--write"]):
            idx = build(json.loads(Path(args[1]).read_text(encoding="utf-8")))
            p = problems(idx)
            if p:
                raise Fault("; ".join(p))
            if args[2:]:
                _write(idx)
            else:
                sys.stdout.write(serialize(idx))
            return 0
        if args in (["render"], ["render", "--write"]):
            idx = load()
            p = problems(idx)
            if p:
                raise Fault("; ".join(p))
            out = render(idx)
            if args[-1] == "--write":
                PAGE.write_text(out, encoding="utf-8")
            else:
                sys.stdout.write(out)
            return 0
        if args == ["check"]:
            idx = load()
            p = problems(idx)
            if not p and PAGE.read_text(encoding="utf-8") != render(idx):
                p.append("docs/subproblems.html is not what render gives from docs/subproblems.json")
            if not p and INDEX.read_text(encoding="utf-8") != serialize(idx):
                p.append("docs/subproblems.json is not in its serialized form")
            for x in p:
                print(f"PROBLEM: {x}")
            print("VALID" if not p else f"INVALID: {len(p)} problem(s)")
            return 0 if not p else 1
    except Fault as f:
        print(f"refused: {f}", file=sys.stderr)
        return 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
