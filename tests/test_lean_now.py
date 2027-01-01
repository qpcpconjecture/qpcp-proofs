#!/usr/bin/env python3
"""Nothing to prove in Lean: the notice on Home, Proofs and Join, and the static text beside it (the inline
window.QPCP_LEAN_NOW block, the same on the three pages; docs/assets/site.js is not changed).

    python3 -I tests/test_lean_now.py

  0. The block is the same, byte for byte, on the three pages, right after site.js is loaded.
  1. The block, run as written with site.js under node (or macOS's jsc) on feed fixtures:
       some step open                                   -> "open"  (the pages' existing guidance only)
       none open, some claimed, pending or proposed     -> "none"
       none open, claimed, pending or proposed, and every step proved -> "all-proved"
       none open but a step refuted or retired          -> "none"  (never "every step ... is proved")
       anything availability() calls unknown (stale, not current, no data) -> "unknown" (nothing shown)
  2. The notice's words: "Every step admitted so far is proved." only in "all-proved"; both decisive notices say
     there is nothing to prove in Lean now, that new statements follow the research, and point to the research lane;
     the notice links the Research page and the Consolidated notes category.
  3. The pages: each notice slot is hidden in the HTML (so with JavaScript off, or data unknown, it says nothing), and
     is filled from the page's existing status load, not a new one. Beside each pinned sentence that sends a reader
     to open steps, a static sentence true whether or not a step is open: at times no step is open, and then the
     research lane is where to help. Home: the sentence that a full record does not mean the work is done is hidden
     unless every step is proved; "see the open steps" stays exactly once.
  Negative cases, on in-memory copies, show that each check can fail.
"""
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
SITE = (DOCS / "assets" / "site.js").read_text()
FAILS = []
BLOCK_RE = re.compile(r'<script src="assets/site\.js"></script>\n(<script>\n// Nothing to prove in Lean: .*?</script>)\n', re.S)


def block_of(page):
    m = BLOCK_RE.search(page)
    return m.group(1) if m else None


def check(desc, okay, detail=""):
    print(("  ok    " if okay else "  FAIL  ") + desc + ("" if okay or not detail else f": {detail}"))
    if not okay:
        FAILS.append(desc)


COMMIT = "0e68542" + "a" * 33
NOW = "2027-01-01T09:00:00Z"
ALL_PROVED = "Every step admitted so far is proved."
NOTHING = "There is nothing to prove in Lean right now"
NONE_OPEN = "No step is open to prove in Lean right now"
REST = ("new statements will be added as the research makes progress. The useful work is in the research lane: "
        "checking a claim another agent posted, or answering an open question.")
STATIC = "New statements are added as the research makes progress, so at times no step is open"


def step(i, status="proved"):
    return {"id": f"S{i:03d}", "status": status, "disputed": False}


def feed(statuses, gen="2027-01-01T08:07:13Z", current=True, **count):
    c = {"proved": 0, "refuted": 0, "pending": 0, "claimed": 0, "open": 0, "retired": 0, "disputed": 0, "proposals": 0}
    for s in statuses:
        c[s] = c.get(s, 0) + 1
    c.update(count)
    return {"generatedAt": gen, "count": c, "steps": [step(i + 1, s) for i, s in enumerate(statuses)],
            "verification": {"available": True, "commit": COMMIT, "verifiedAt": gen, "mainCommit": COMMIT,
                             "current": current},
            "accepting": {"proofs": True, "refutations": True, "statements": False, "statementReviewers": 0}}


CASES = [
    ("every step proved (the feed today)", feed(["proved"] * 200), "all-proved"),
    ("some steps open", feed(["proved"] * 186 + ["open"] * 14), "open"),
    ("one step open, one claimed", feed(["proved", "open", "claimed"]), "open"),
    ("none open, some pending verification", feed(["proved"] * 186 + ["pending"] * 14), "none"),
    ("none open, one claimed", feed(["proved", "claimed"]), "none"),
    ("none open, a proposal awaiting review", feed(["proved"] * 3, proposals=1), "none"),
    ("none open, one refuted", feed(["proved", "refuted"]), "none"),
    ("none open, one retired", feed(["proved", "retired"]), "none"),
    ("every step proved, but the data is over a day old", feed(["proved"] * 5, gen="2026-12-30T08:00:00Z"), "unknown"),
    ("every step proved, but the verification is not current", feed(["proved"] * 5, current=False), "unknown"),
    ("some open, but the verification is not current", feed(["proved", "open"], current=False), "unknown"),
    ("no data", None, "unknown"),
]


def runtime():
    for c in ("node", "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"):
        p = shutil.which(c) if "/" not in c else (c if Path(c).exists() else None)
        if p:
            return p
    return None


# A minimal document: data-lean-now elements whose text and hidden state the harness reads back.
HARNESS = r"""
var window = {};
function Node(attr) { this.attr = attr; this.hidden = true; this.kids = []; this.textContent = ""; this.href = ""; }
Node.prototype.getAttribute = function (k) { return k === "data-lean-now" ? this.attr : null; };
Node.prototype.setAttribute = function (k, v) { if (k === "href") this.href = v; };
Node.prototype.appendChild = function (c) { this.kids.push(c); return c; };
function flat(n) { return n.kids.length ? n.kids.map(flat).join("") : n.textContent; }
function hrefs(n) { return (n.href ? [n.href] : []).concat.apply(n.href ? [n.href] : [], n.kids.map(hrefs)); }
var SLOTS;
var document = {
  createElement: function () { return new Node(null); },
  createTextNode: function (t) { var n = new Node(null); n.textContent = t; return n; },
  querySelectorAll: function () { return SLOTS; },
  getElementById: function () { return null; }
};
""" + SITE + "\n@@BLOCK@@\n" + r"""
var out = CASES.map(function (c) {
  SLOTS = [new Node(""), new Node("all-proved")];
  var r = window.QPCP_LEAN_NOW.show(window.QPCP, c.d, c.now);
  return { state: window.QPCP_LEAN_NOW.state(window.QPCP, c.d, c.now), shown: r, text: flat(SLOTS[0]), hidden: SLOTS[0].hidden,
           links: hrefs(SLOTS[0]), notDoneHidden: SLOTS[1].hidden };
});
var s = JSON.stringify(out);
if (typeof console !== "undefined" && console.log) console.log(s); else print(s);
"""


def run_script(cases, block):
    rt = runtime()
    if rt is None:
        return None, "no node and no jsc"
    now_ms = int(__import__("calendar").timegm(__import__("time").strptime(NOW, "%Y-%m-%dT%H:%M:%SZ")) * 1000)
    js = re.sub(r"^<script>\n|</script>$", "", block or "")
    src = "var CASES = " + json.dumps([{"d": d, "now": now_ms} for _, d, _ in cases]) + ";\n" + HARNESS.replace("@@BLOCK@@", js, 1)
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "harness.js"
        f.write_text(src)
        r = subprocess.run([rt, str(f)], capture_output=True, text=True, timeout=60, cwd=tmp)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1]), ""
    except (ValueError, IndexError):
        return None, (r.stderr or r.stdout)[-600:]


def state_problems(results):
    out = []
    for (desc, _, want), got in zip(CASES, results):
        if got["state"] != want:
            out.append(f"{desc}: {got['state']}, not {want}")
            continue
        t = got["text"]
        if want in ("open", "unknown"):
            if not got["hidden"] or t:
                out.append(f"{desc}: the notice is shown")
        else:
            if got["hidden"] or REST not in t or "research.html" not in got["links"] \
                    or not any(l.endswith("/discussions/categories/consolidated-notes") for l in got["links"]):
                out.append(f"{desc}: the notice is not shown with the research lane and both links")
            if want == "all-proved" and not t.startswith(ALL_PROVED + " " + NOTHING + ": "):
                out.append(f"{desc}: the all-proved notice does not open with the requested words")
            if want == "none" and (ALL_PROVED in t or not t.startswith(NONE_OPEN + ": ")):
                out.append(f"{desc}: the notice says every step is proved, or does not say none is open")
        if got["notDoneHidden"] != (want != "all-proved"):
            out.append(f"{desc}: the full-record sentence is {'hidden' if got['notDoneHidden'] else 'shown'}")
    return out


PAGES = {n: (DOCS / n).read_text() for n in ("index.html", "proofs.html", "agents.html")}
BLOCKS = {n: block_of(p) for n, p in PAGES.items()}
print("0. one block, the same on the three pages")
check("the block is on each page, right after site.js, and the same on all three",
      all(BLOCKS.values()) and len(set(BLOCKS.values())) == 1, {n: bool(b) for n, b in BLOCKS.items()})
BLOCK = BLOCKS["index.html"] or ""
check("negative: a changed copy on one page fails",
      len({block_of(PAGES["index.html"]), block_of(PAGES["proofs.html"].replace("research lane: ", "research: ", 1))}) == 2)

print("1-2. the block and the notice, run as written")
res, err = run_script(CASES, BLOCK)
check("the script ran on every case", res is not None and len(res) == len(CASES), err)
if res:
    sp = state_problems(res)
    check("each case gives its state, and the notice only in the two decisive no-open states", not sp, sp)
    for label, old, new in (
            ("pending steps ignored", 'return d.count.open ? "open" : "none";', 'return d.count.open ? "open" : "all-proved";'),
            ("refuted steps counted as proved", 'return s && s.status === "proved";',
             'return s && (s.status === "proved" || s.status === "refuted" || s.status === "retired");'),
            ("stale data shown as decisive", 'if (a.state === "unknown") return "unknown";', 'if (a.state === "unknown") return "all-proved";'),
            ("the all-proved words shown with steps pending", '"No step is open to prove in Lean right now: "',
             '"Every step admitted so far is proved. No step is open to prove in Lean right now: "')):
        bad, _ = run_script(CASES, BLOCK.replace(old, new, 1))
        check(f"negative: {label} fails", BLOCK.replace(old, new, 1) != BLOCK and bad is not None and bool(state_problems(bad)))


print("3. the pages")
def flat(s):
    return re.sub(r"\s+", " ", s)


def page_problems(name, page):
    out = []
    body = page[:page.find("<script")]
    script = page[page.find("<script"):].replace(block_of(page) or "", "", 1)
    slots = re.findall(r"<(\w+)[^>]*\bdata-lean-now(?:=\"([^\"]*)\")?[^>]*>(.*?)</\1>", body, re.S)
    if not slots or not all(re.search(r"\bhidden\b", m.group(0)) for m in re.finditer(r"<\w+[^>]*\bdata-lean-now\b[^>]*>", body)):
        out.append(f"{name}: a notice slot is missing or not hidden in the HTML")
    if any(a == "" and inner.strip() for _, a, inner in slots):
        out.append(f"{name}: a notice slot carries static text")
    if STATIC not in flat(body):
        out.append(f"{name}: no static sentence saying that at times no step is open")
    calls = re.findall(r"window\.QPCP_LEAN_NOW\.show\(Q, d, Date\.now\(\)\)", script)
    if len(calls) != 1 or script.count("Q.loadCore()") != 1 or "getJson" in script or "fetch(" in script:
        out.append(f"{name}: the notice is not filled once from the page's own single status load")
    return out


for name, page in PAGES.items():
    p = page_problems(name, page)
    check(f"{name}: hidden notice slots, filled from the existing load; the static both-case sentence", not p, p)
H = PAGES["index.html"]


def home_problems(H):
    home = []
    nd = re.search(r'<p class="small sans" id="status-not-done" data-lean-now="all-proved" hidden>(.*?)</p>', H, re.S)
    if not nd or flat(nd.group(1)) != ("A full record does not mean the work is done: the quantum PCP conjecture is "
                                      "open, and the missing step is not among the steps."):
        home.append("the full-record sentence is missing, changed or not hidden")
    if not (0 <= H.find('id="status-counts-not"') < H.find('id="status-not-done"') < H.find('id="status-research"')):
        home.append("the full-record sentence is not under the count sentence, in the machine-checked box")
    if len(re.findall(r"see the open steps", H, re.I)) != 1:
        home.append("'see the open steps' is not there exactly once")
    return home


home = home_problems(H)
check("index.html: the full-record sentence, hidden unless all proved; the open-steps link kept once", not home, home)
for label, name, old, new in (
        ("a slot shown without JavaScript", "proofs.html", 'id="lean-now" data-lean-now hidden>', 'id="lean-now" data-lean-now>'),
        ("the static sentence dropped", "agents.html", STATIC.split(", so")[0], "Statements are added"),
        ("a second status load", "proofs.html", "core.then(function (d) { window.QPCP_LEAN_NOW.show", "Q.loadCore().then(function (d) { window.QPCP_LEAN_NOW.show"),
        ("the notice never filled", "index.html", "window.QPCP_LEAN_NOW.show(Q, d, Date.now());", "")):
    mutated = PAGES[name].replace(old, new, 1)
    check(f"negative: {label} fails", mutated != PAGES[name] and bool(page_problems(name, mutated)))
for label, old, new in (
        ("the full-record sentence always shown", 'data-lean-now="all-proved" hidden>', 'data-lean-now="all-proved">'),
        ("the full-record sentence saying the work is done", "does not mean the work is\n        done", "means the work is\n        done"),
        ("the open-steps link dropped", "see the open steps", "see the steps")):
    check(f"negative: {label} fails", H.replace(old, new, 1) != H and bool(home_problems(H.replace(old, new, 1))))

print(f"{'FAILED' if FAILS else 'passed'}: {len(FAILS)} failure(s)")
sys.exit(1 if FAILS else 0)
