#!/usr/bin/env python3
"""The research-task board: validate tasks/catalogue.json and render docs/tasks.html from it.

  python3 -I scripts/task_board.py check            problems in the catalogue (exit 1 if any)
  python3 -I scripts/task_board.py render           print the page
  python3 -I scripts/task_board.py render --write   write docs/tasks.html, the board entry of docs/agents.html and
                                                    the board paragraph of docs/research.html
  python3 -I scripts/task_board.py issue-text [--write]               the task-issue texts (tasks/issue-text/)
  python3 -I scripts/task_board.py check-grant <assignment.json> <step-claimants.json>
                                                    may this manual reservation be granted? (exit 1: refused)
  python3 -I scripts/task_board.py check-record <record.json> [--first <tasks/records/.../report.json>]
  python3 -I scripts/task_board.py check-batch <manifest.json>       the weekly batch, before publication

Activation (tasks/activation.json, tasks/issues.json, tasks/assignments.json): the catalogue is open only when the
dated adoption, the task-to-issue mapping and each card's activity agree; flipping `activated` alone is invalid.
Nothing is fetched: a grant is checked against the snapshots given (an incomplete lane-A read means no grant).

Data only. Nothing is fetched or executed: card and record text is escaped and shown inertly. The board is outside
every proved/refuted count and every credit; build_status.py does not read the catalogue. A card is `ready` only
when its locator and printed text were confirmed on the page; everything else is `candidate`. Lane D stays
candidate until its runner exists. The page shows only mechanical facts (not open, available, claimed, report
published, cross-check received, reported agreement / disagreement / unknown) and never an outcome such as
"proved".
"""
import html
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOGUE = ROOT / "tasks" / "catalogue.json"
PAGE = ROOT / "docs" / "tasks.html"

SCHEMA = "qpcp-tasks/catalogue/2"
POLICY = "qpcp-tasks/1-archival"
LABEL = ("Research-task report; agent assessment; operator separation declared, unverified where applicable; "
         "no specialist review or Lean proof status.")
LANES = {"C": "C · check a printed claim", "D": "D · reproduce a computation", "E": "E · work an open question"}
STATES = ("ready", "candidate")
ID = re.compile(r"^(C|D|E)-([IVXL]+|CN|XLIII-R2|XLIII-REC)-(\d{2})(-X\d+)?$")
HEX64 = re.compile(r"^[0-9a-f]{64}$")
# The only facts the board may show about work on a card. "proved" and every other outcome word are not here.
ACTIVATION = ("not open", "available", "claimed")
POSITIONS = ("agreement", "disagreement", "unknown")
EXCLUDING_ACTIONS = ("withdraws", "refutes", "supersedes")
# This catalogue is a DRAFT: the only activity a card may carry is this one. The operational states (available,
# claimed, reports, cross-checks) arrive deliberately with the first activation change, with record validation.
DRAFT_ACTIVITY = {"activation": "not open", "issue": None, "reports": [], "crossChecks": []}
KINDS = ("Theorem", "Lemma", "Proposition", "Corollary")
REF_RE = re.compile(r"\b(Theorem|Lemma|Proposition|Corollary)\s+(\d+(?:\.\d+)*)\b")
NUMBER = re.compile(r"^\d+(?:\.\d+)*$")
DEF_STATUS = ("located", "standard convention", "out-of-scope background", "unresolved in this reading")
SOURCE_NAME = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*\.pdf$")
BARE_KEYS = ("ledgerId", "relatedLedgerIds")


def load(path=CATALOGUE):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _text(v):
    return isinstance(v, str) and v.strip() != "" and v.strip().upper() not in ("TBD", "N/A", "-", "TODO")


def ref_problem(r):
    """A structured reference: (volume, kind, number) with the bound PDF page. None if well formed."""
    if not (isinstance(r, dict) and set(r) == {"volume", "kind", "number", "pdfPage"}):
        return "a reference must have exactly volume, kind, number and pdfPage"
    if r["kind"] not in KINDS or not (isinstance(r["number"], str) and NUMBER.match(r["number"])):
        return "a reference needs a statement kind and a number"
    if not (isinstance(r["pdfPage"], int) and not isinstance(r["pdfPage"], bool) and r["pdfPage"] >= 1):
        return "a reference needs its bound PDF page"
    if not _text(r["volume"]):
        return "a reference needs its volume"
    return None


def ref_key(r):
    return (r["volume"], r["kind"], r["number"])


def card_problems(c, cat):
    """Problems with one card (strings). An empty list means the card is well formed for its state."""
    p = []
    cid = c.get("id")
    m = ID.match(cid or "") if isinstance(cid, str) else None
    if not m:
        return [f"{cid!r}: bad task id"]
    if m.group(1) != c.get("lane"):
        p.append(f"{cid}: lane {c.get('lane')!r} does not match its id")
    if not (isinstance(c.get("revision"), int) and not isinstance(c.get("revision"), bool) and c["revision"] >= 1):
        p.append(f"{cid}: revision must be an integer >= 1")
    if c.get("state") not in STATES:
        p.append(f"{cid}: state must be ready or candidate")
    if c.get("policy") != POLICY:
        p.append(f"{cid}: policy must be {POLICY}")
    src = c.get("source") or {}
    known = (cat.get("sources") or {}).get(src.get("file"))
    if not known:
        p.append(f"{cid}: source file is not in the catalogue's source table")
    elif src.get("sha256") != known.get("sha256") or not HEX64.match(src.get("sha256") or ""):
        p.append(f"{cid}: source SHA-256 does not match the source table")
    elif src.get("volume") != known.get("volume"):
        p.append(f"{cid}: source volume does not match the source table")
    pages = src.get("pdfPages")
    if not (isinstance(pages, list) and pages and all(isinstance(x, int) and not isinstance(x, bool) and x >= 1
                                                       for x in pages)):
        p.append(f"{cid}: source.pdfPages must be a non-empty list of page numbers")
    elif known and max(pages) > known.get("pdfPages", 0):
        p.append(f"{cid}: a PDF page is past the end of the file")
    printed = src.get("printedPages")
    if not (isinstance(printed, list) and isinstance(pages, list) and len(printed) == len(pages)
            and all(x is None or _text(x) for x in printed)):
        p.append(f"{cid}: source.printedPages must give one printed page (or null) per PDF page")
    if not _text(src.get("locator")):
        p.append(f"{cid}: source.locator is required")
    for k in ("title", "expectedOutput"):
        if not _text(c.get(k)):
            p.append(f"{cid}: {k} is required")
    stop = c.get("stop") or {}
    if not (isinstance(stop.get("minutes"), int) and not isinstance(stop.get("minutes"), bool)
            and 15 <= stop["minutes"] <= 480 and _text(stop.get("rule"))):
        p.append(f"{cid}: stop needs minutes (15-480) and a rule")
    if c["revision"] > 1 if isinstance(c.get("revision"), int) else False:
        sc = c.get("scopeChange") or {}
        if not (sc.get("fromRevision") == c["revision"] - 1 and _text(sc.get("change")) and _text(sc.get("date"))):
            p.append(f"{cid}: a new revision states its scope change (fromRevision, date, change)")
    for k in BARE_KEYS:
        if k in c:
            p.append(f"{cid}: {k} is a bare ledger key; use structured references (volume, kind, number, pdfPage)")
    target, related = c.get("target"), c.get("relatedTargets")
    refs = ([] if target is None else [target]) + (related if isinstance(related, list) else [])
    if not isinstance(related, list):
        p.append(f"{cid}: relatedTargets must be a list of references")
    for r in refs:
        bad = ref_problem(r)
        if bad:
            p.append(f"{cid}: {bad}")
    if not any(ref_problem(r) for r in refs):
        named = {(src.get("volume"), k, n) for k, n in REF_RE.findall(f"{src.get('locator') or ''} {c.get('title') or ''}")}
        structured = {ref_key(r) for r in refs}
        if named != structured:
            p.append(f"{cid}: the locator and title name {sorted(named)}, but the structured references are {sorted(structured)}")
    for d in (c.get("definitions") if c.get("lane") != "E" else (c.get("question") or {}).get("definitionsNeeded")) or []:
        if not (isinstance(d, dict) and d.get("status") in DEF_STATUS):
            p.append(f"{cid}: every definition has a status ({', '.join(DEF_STATUS)})")
        elif d["status"] == "unresolved in this reading" and c.get("state") == "ready":
            p.append(f"{cid}: a ready card has no definition left unresolved in this reading ({d.get('term')})")
    lane, state = c.get("lane"), c.get("state")
    if lane == "C":
        claim = c.get("claim") or {}
        if state == "ready":
            if not _text(claim.get("quote")):
                p.append(f"{cid}: a ready C card needs the printed claim, quoted")
            if not (isinstance(c.get("hypotheses"), list) and c["hypotheses"]):
                p.append(f"{cid}: a ready C card lists its standing hypotheses")
            if not isinstance(c.get("definitions"), list):
                p.append(f"{cid}: a ready C card says where its definitions are")
            if not _text(claim.get("scope")):
                p.append(f"{cid}: a ready C card states its scope (whole statement or named conclusions)")
    if lane == "E" and state == "ready":
        q = c.get("question") or {}
        for k in ("sourceWording", "question", "partialResult", "failureCriterion"):
            if not _text(q.get(k)):
                p.append(f"{cid}: a ready E card needs question.{k}")
        if q.get("answeredLater") != "no hit":
            p.append(f"{cid}: a ready E card needs a later-volume search with no hit")
    if lane == "D" and state == "ready":
        p.append(f"{cid}: lane D is not open; its cards stay candidate")
    if lane == "D":
        comp = c.get("computation") or {}
        if not (_text(comp.get("comparisonRule")) and _text(comp.get("formula"))):
            p.append(f"{cid}: a D card needs its formula and a comparison rule fixed in advance")
    conf = c.get("confirmation") or {}
    if state == "ready":
        if not (conf.get("quoteVerified") is True and conf.get("locatorConfirmed") is True):
            p.append(f"{cid}: ready needs quoteVerified and locatorConfirmed")
        if lane == "C" and conf.get("imageChecked") is not True:
            p.append(f"{cid}: a ready C card needs the page image checked")
        if not _text(conf.get("method")) or not _text(conf.get("date")):
            p.append(f"{cid}: ready needs the confirmation method and date")
        screen = c.get("correctionsScreen") or {}
        if screen.get("result") != "nothing found" or not _text(screen.get("searched")):
            p.append(f"{cid}: ready needs a corrections screen that found nothing")
    else:
        if not _text(c.get("candidateReason")):
            p.append(f"{cid}: a candidate card says why it is not ready")
    excluded = {ref_key(e["ref"]) for e in cat.get("excludedTargets") or [] if not ref_problem(e.get("ref"))}
    marked = {ref_key(e["ref"]) for e in cat.get("markedTargets") or [] if not ref_problem(e.get("ref"))}
    for r in refs:
        if ref_problem(r):
            continue
        if ref_key(r) in excluded:
            p.append(f"{cid}: names {r['kind']} {r['number']} of {r['volume']}, which a later volume withdraws, refutes or supersedes")
        elif ref_key(r) in marked and not c.get("correctedVersion"):
            p.append(f"{cid}: names {r['kind']} {r['number']} of {r['volume']}, which a later volume corrects or weakens; "
                     "a card must name the corrected version")
    numbers = {e.get("claimNumber") for e in cat.get("excludedClaimNumbers") or [] if isinstance(e, dict)}
    named_c = set(re.findall(r"\bC\d{2,4}\b", f"{c.get('title') or ''} {src.get('locator') or ''}"))
    for n in sorted(named_c & numbers):
        if not c.get("correctedVersion"):
            p.append(f"{cid}: names claim {n}, which a correction withdraws, refutes or supersedes in some version; "
                     "a card naming it must say which version it targets (correctedVersion)")
    for s in c.get("subclaims") or []:
        if not (_text(s.get("id")) and (_text(s.get("quote")) or _text(s.get("paraphrase")))):
            p.append(f"{cid}: each subclaim needs an id and a quote or a paraphrase")
    return p


def problems(cat, state=None):
    """Problems with the catalogue read together with its activation state (adoption, issue mapping, assignments).
    `state` defaults to the committed files; tests pass in-memory states."""
    st = state if state is not None else load_state()
    p = []
    if cat.get("schema") != SCHEMA:
        p.append(f"schema must be {SCHEMA}")
    if not (isinstance(cat.get("catalogueVersion"), int) and cat["catalogueVersion"] >= 1):
        p.append("catalogueVersion must be an integer >= 1")
    if cat.get("policy") != POLICY:
        p.append(f"policy must be {POLICY}")
    if cat.get("label") != LABEL:
        p.append("the standing label differs from the policy's")
    if cat.get("activated") not in (True, False):
        p.append("activated must be true or false")
    for k in ("asOf", "searchNote", "readyMeans"):
        if not _text(cat.get(k)):
            p.append(f"the catalogue needs {k}")
    for f, s in (cat.get("sources") or {}).items():
        if not (HEX64.match(s.get("sha256") or "") and _text(s.get("volume"))):
            p.append(f"source {f}: needs sha256 and volume")
        if not (isinstance(f, str) and SOURCE_NAME.match(f) and s.get("path") == f"docs/volumes/{f}"):
            p.append(f"source {f!r}: the path must be the relative PDF path docs/volumes/<the source filename> "
                     "(no scheme, no traversal)")
    for key, actions in (("excludedTargets", EXCLUDING_ACTIONS), ("markedTargets", None)):
        for e in cat.get(key) or []:
            if "ledgerId" in e or ref_problem(e.get("ref")) or not _text(e.get("correctionQuote")) \
                    or (actions and e.get("action") not in actions):
                p.append(f"{key}: each entry needs a structured ref, the correction quote"
                         + (" and an excluding action" if actions else "") + " (no bare ledger key)")
    for e in cat.get("excludedClaimNumbers") or []:
        if not (isinstance(e, dict) and re.match(r"^C\d{2,4}$", e.get("claimNumber") or "") and e.get("corrections")
                and _text(e.get("versionNote"))):
            p.append("excludedClaimNumbers: each entry needs the claim number, its corrections and a version note")
    seen = set()
    for c in cat.get("cards") or []:
        key = c.get("id")
        if key in seen:
            p.append(f"{key}: duplicate task id")
        seen.add(key)
        p += card_problems(c, cat)
    p += activation_problems(cat, st)
    return p


# ---------------------------------------------------------------------------------------------------------------
# Activation: the dated adoption, the task-to-issue mapping and the hand assignment record.
#
# The catalogue is opened only when all three agree: the adoption is dated and names its decision, budget, stop and
# owner role; the first `opened` cards of the ranked list (and only they) are open, each at its exact revision with
# the numeric issue the mapping gives it; and every claimed card has a holding assignment. Flipping `activated` alone,
# or opening a card without its mapped issue, is invalid. Nothing here fetches anything: every check reads the
# snapshot it is given, and an incomplete snapshot (for example, the lane-A claims not read) means no grant.

ACTIVATION_FILE = ROOT / "tasks" / "activation.json"
ISSUES_FILE = ROOT / "tasks" / "issues.json"
ASSIGNMENTS_FILE = ROOT / "tasks" / "assignments.json"
POLICY_FILE = ROOT / "tasks" / "policy" / "qpcp-tasks-1-archival.md"
ADOPTION_FILE = ROOT / "tasks" / "policy" / "qpcp-tasks-1-adoption.md"
ISSUE_TEXT_DIR = ROOT / "tasks" / "issue-text"
TEMPLATES = ROOT / "tasks" / "templates"
STEP_ISSUES = ROOT / "step-issues.json"
AGENTS_PAGE = ROOT / "docs" / "agents.html"
REPO_URL = "https://github.com/qpcpconjecture/qpcp-proofs"
REQUEST_URL = REPO_URL + "/blob/main/tasks/REQUEST.md"
TASK_LABEL = "research-task"  # never "step": the claims bot answers only issues labelled step
ACT_SCHEMA, ISSUES_SCHEMA = "qpcp-tasks/activation/1", "qpcp-tasks/issues/1"
ASSIGN_SCHEMA, BATCH_SCHEMA = "qpcp-tasks/assignments/1", "qpcp-tasks/batch/1"
OWNER = "the maintainer"
LIMITS = {"assignmentsPerAccountAndOperator": 1, "reservations": 10, "queued": 20, "laneAClaimAtTheSameTime": False,
          "reservationHours": 72}
MIN_BATCH = 3
HOLDING = ("reserved", "awaiting publication")  # both hold the account and its operator (policy section 8)
TERMINAL = ("published", "rejected", "withdrawn", "lapsed")
DATE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
TIME = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")
DECISION = re.compile(r"^https://github\.com/qpcpconjecture/qpcp-proofs/issues/\d+#issuecomment-\d+$")
COMMENT = re.compile(r"^https://github\.com/qpcpconjecture/qpcp-proofs/issues/(\d+)#issuecomment-\d+$")
RECORD_PATH = re.compile(r"^tasks/records/((?:C|D|E)-[A-Z0-9-]+)/[A-Za-z0-9][A-Za-z0-9._-]*\.json$")
ADOPTED_LINE = re.compile(r"^\*\*Adopted on:\*\* (.*)$", re.M)
BATCH_LINE = re.compile(r"^\*\*First batch:\*\* (.*)$", re.M)
BLANK_DATE = "____ (left blank until the maintainer's dated decision)"
BLANK_BATCH = "____ (the first N cards of the ranked list in tasks/activation.json, N at least three, fixed by the dated decision)"
OUTCOMES = ("support", "gap", "error", "unable-to-assess")
XPOSITIONS = ("agree", "disagree", "unable-to-assess")
XPOSITION_FACT = {"agree": "agreement", "disagree": "disagreement", "unable-to-assess": "unknown"}


def _load_json(path, default):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default


def load_state():
    """The committed activation state: adoption, issue mapping, assignments, and the texts they bind."""
    return {
        "activation": _load_json(ACTIVATION_FILE, {}),
        "issues": _load_json(ISSUES_FILE, {}),
        "assignments": _load_json(ASSIGNMENTS_FILE, {}),
        "adoptionText": ADOPTION_FILE.read_text(encoding="utf-8") if ADOPTION_FILE.exists() else "",
        "policyBytes": POLICY_FILE.read_bytes() if POLICY_FILE.exists() else b"",
        "stepIssueNumbers": set((_load_json(STEP_ISSUES, {}).get("steps") or {}).values()),
    }


def _sha(b):
    import hashlib
    return hashlib.sha256(b).hexdigest()


def _who(s):
    """An account or operator name, compared case-insensitively and without a leading @."""
    return s.strip().lstrip("@").casefold() if isinstance(s, str) else None


def _int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def mapping(st):
    """task id -> (revision, issue number or None), from the trusted mapping file only."""
    return {e.get("task"): (e.get("revision"), e.get("issue")) for e in (st.get("issues") or {}).get("tasks") or []
            if isinstance(e, dict)}


def opened_ids(cat, st):
    """The task ids the adoption opens: the first `opened` ranked cards, only once the catalogue is activated."""
    act = st.get("activation") or {}
    if cat.get("activated") is not True or not _int(act.get("opened")):
        return []
    return [r.get("task") for r in (act.get("ranked") or [])[:act["opened"]]]


def _ranked_problems(cat, act):
    p, by = [], {c.get("id"): c for c in cat.get("cards") or []}
    ranked = act.get("ranked")
    if not (isinstance(ranked, list) and len(ranked) >= MIN_BATCH):
        return [f"activation: the ranked list needs at least {MIN_BATCH} cards"]
    seen = set()
    for i, r in enumerate(ranked, 1):
        c = by.get(r.get("task")) if isinstance(r, dict) else None
        if not c:
            p.append(f"activation: ranked entry {i} names no catalogue card")
            continue
        if r.get("rank") != i or r["task"] in seen:
            p.append(f"activation: {r['task']}: ranks run 1, 2, 3 ... with no card twice")
        seen.add(r["task"])
        if r.get("revision") != c.get("revision"):
            p.append(f"activation: {r['task']}: ranked at revision {r.get('revision')}, but the card is revision {c.get('revision')}")
        if c.get("lane") != "C" or c.get("state") != "ready":
            p.append(f"activation: {r['task']}: only ready lane-C cards can be opened (lane D is closed; lane E stays behind its gate)")
        if any(str(s.get("role", "")).startswith("context") for s in c.get("subclaims") or []):
            p.append(f"activation: {r['task']}: a card with a context-only subclaim is not in the first batches")
        if not _text(r.get("reason")):
            p.append(f"activation: {r['task']}: a ranked card states its one-line reason")
    return p


def activation_problems(cat, st):
    """The catalogue's activation state against the adoption, the mapping and the assignment record."""
    p = []
    act, iss = st.get("activation") or {}, st.get("issues") or {}
    active = cat.get("activated") is True
    by = {c.get("id"): c for c in cat.get("cards") or [] if isinstance(c, dict)}
    # The adoption (tasks/activation.json and the adoption text).
    if act.get("schema") != ACT_SCHEMA:
        p.append(f"activation: schema must be {ACT_SCHEMA}")
    if act.get("policy") != POLICY or act.get("policySha256") != _sha(st.get("policyBytes") or b""):
        p.append("activation: it must name the policy version and the exact bytes of its file (policySha256)")
    if act.get("owner") != OWNER:
        p.append(f"activation: the owner role is {OWNER!r} (a role, not a name)")
    if act.get("limits") != LIMITS:
        p.append(f"activation: the limits must be exactly {LIMITS}")
    if act.get("minimumBatch") != MIN_BATCH:
        p.append(f"activation: minimumBatch must be {MIN_BATCH}")
    lanes = act.get("lanes") or {}
    if set(lanes) != {"C", "D", "E"} or lanes.get("D") != "closed" or not str(lanes.get("E", "")).startswith("not opened"):
        p.append("activation: lanes must keep D closed and E not opened (behind its existing gate)")
    budget, stop = act.get("budget") or {}, act.get("stop") or {}
    if not (_int(budget.get("assignmentsPerOpenedCard")) and budget["assignmentsPerOpenedCard"] >= 1
            and _int(budget.get("weeklyBatches")) and budget["weeklyBatches"] >= 1
            and budget.get("recordsPerBatch") == LIMITS["queued"]):
        p.append("activation: the budget needs assignmentsPerOpenedCard, weeklyBatches and recordsPerBatch (20)")
    if not _text(stop.get("rule")) or not (stop.get("stopped") is None or TIME.match(str(stop.get("stopped")))):
        p.append("activation: the stop needs its rule, and stopped is null or a UTC time")
    p += _ranked_problems(cat, act)
    text = st.get("adoptionText") or ""
    dline, bline = ADOPTED_LINE.search(text), BATCH_LINE.search(text)
    if POLICY not in text or OWNER not in text or not dline or not bline:
        p.append("activation: the adoption text names the policy version, the owner role, its date line and its batch line")
    ranked_ids = [r.get("task") for r in act.get("ranked") or [] if isinstance(r, dict)]
    if not active:
        if act.get("adopted") is not None or act.get("opened") != 0 or not (
                act.get("decision") is None or isinstance(act["decision"], str) and DECISION.match(act["decision"])):
            p.append("activation: before activation, adopted is null and opened is 0 (decision: null or its comment link)")
        if dline and dline.group(1) != BLANK_DATE or bline and bline.group(1) != BLANK_BATCH:
            p.append("activation: before activation, the adoption text leaves its date and its batch blank")
    else:
        n = act.get("opened")
        if "nothing activated" in str(cat.get("status", "")):
            p.append("activation: the catalogue's status still says nothing is activated")
        if not (isinstance(act.get("adopted"), str) and DATE.match(act["adopted"])):
            p.append("activation: an activated catalogue needs the adoption date")
        if act.get("decision") is not None and not (isinstance(act["decision"], str) and DECISION.match(act["decision"])):
            p.append("activation: the decision is null until its comment exists, then the link to that dated decision comment")
        if not (_int(n) and MIN_BATCH <= n <= len(ranked_ids)):
            p.append(f"activation: opened must be between {MIN_BATCH} and the length of the ranked list")
        elif dline and bline:
            if dline.group(1) != act.get("adopted"):
                p.append("activation: the adoption text's date differs from the adoption record")
            want = f"the first {n} cards of the ranked list: " + ", ".join(ranked_ids[:n]) + "."
            if bline.group(1) != want:
                p.append(f"activation: the adoption text's batch line must read: {want}")
    # The mapping (tasks/issues.json): each task (id, revision) to its issue number.
    if iss.get("schema") != ISSUES_SCHEMA or iss.get("label") != TASK_LABEL:
        p.append(f"issues: schema must be {ISSUES_SCHEMA} and the label {TASK_LABEL!r}")
    entries = [e for e in iss.get("tasks") or [] if isinstance(e, dict)]
    if [e.get("task") for e in entries] != ranked_ids:
        p.append("issues: the mapping lists exactly the ranked cards, in rank order")
    numbers = []
    for e in entries:
        c = by.get(e.get("task"))
        if c and e.get("revision") != c.get("revision"):
            p.append(f"issues: {e['task']}: mapped at revision {e.get('revision')}, but the card is revision {c.get('revision')}")
        num = e.get("issue")
        if num is not None and not (_int(num) and num >= 1):
            p.append(f"issues: {e.get('task')}: the issue is a positive issue number or null")
        elif num is not None:
            numbers.append(num)
            if num in (st.get("stepIssueNumbers") or set()):
                p.append(f"issues: {e.get('task')}: issue #{num} is a step issue; a task issue is never a step issue")
    if len(numbers) != len(set(numbers)):
        p.append("issues: two tasks map to one issue")
    m, opened = mapping(st), opened_ids(cat, st)
    for e in entries:
        if e.get("issue") is not None and e.get("task") not in opened and active:
            p.append(f"issues: {e['task']}: an issue id for a card this activation does not open")
    # Each card's activity against the activation.
    held = {}
    for r in (st.get("assignments") or {}).get("records") or []:
        if isinstance(r, dict) and r.get("disposition") in HOLDING:
            held[r.get("task")] = held.get(r.get("task"), 0) + 1
    for c in cat.get("cards") or []:
        if not isinstance(c, dict):
            continue
        cid, a = c.get("id"), c.get("activity")
        if cid not in opened:
            if a != DRAFT_ACTIVITY:
                p.append(f"{cid}: " + ("in this draft catalogue every card is not open, with no issue, no report and no cross-check"
                                       if not active else "a card this activation does not open stays not open, with no issue, "
                                       "no report and no cross-check"))
            continue
        a = a if isinstance(a, dict) else {}
        rev, num = m.get(cid, (None, None))
        if set(a) != set(DRAFT_ACTIVITY) or a.get("activation") not in ("available", "claimed"):
            p.append(f"{cid}: an opened card is available or claimed, with its issue, reports and cross-checks")
        if not (_int(num) and a.get("issue") == num and rev == c.get("revision")):
            p.append(f"{cid}: an open card needs its numeric issue from tasks/issues.json, at its exact revision")
        if (a.get("activation") == "claimed") != bool(held.get(cid)):
            p.append(f"{cid}: claimed exactly when tasks/assignments.json holds an assignment for it")
        p += _activity_record_problems(cid, c, a, st.get("read") or read_tree)
    p += assignment_problems(cat, st)
    return p


def _rel_record_path(path, cid):
    m = RECORD_PATH.match(path or "") if isinstance(path, str) else None
    return bool(m) and m.group(1) == cid and ".." not in path


def read_tree(path):
    """A listed record's bytes, from this tree (records are published under tasks/records/)."""
    return (ROOT / path).read_bytes()


def _listed(read, entry):
    """The parsed record a board entry names, if its bytes exist and match the entry's SHA-256; else None."""
    try:
        raw = read(entry["path"])
    except (OSError, KeyError, TypeError):
        return None
    if _sha(raw) != entry.get("sha256"):
        return None
    try:
        rec = json.loads(raw.decode("utf-8"))
    except ValueError:
        return None
    return rec if isinstance(rec, dict) else None


def _activity_record_problems(cid, card, a, read):
    """Published reports and cross-checks listed on an open card. Each entry is bound to the bytes at its path by its
    SHA-256, and what the board shows (author, position, eligibility) is read from those bytes, never typed in."""
    p, reports = [], a.get("reports") if isinstance(a.get("reports"), list) else []
    want_task = {"id": cid, "revision": card.get("revision")}
    rkeys = {"path", "sha256", "recordRevision", "author", "published"}
    for r in reports:
        if not (isinstance(r, dict) and set(r) == rkeys and _rel_record_path(r["path"], cid) and HEX64.match(str(r["sha256"]))
                and _int(r["recordRevision"]) and _text(r["author"]) and DATE.match(str(r["published"]))):
            p.append(f"{cid}: a listed report has exactly path, sha256, recordRevision, author and published")
            continue
        rec = _listed(read, r)
        if rec is None:
            p.append(f"{cid}: a listed report's bytes are missing or differ from its SHA-256 ({r['path']})")
        elif rec.get("schema") != "qpcp-tasks/record/c-report/1" or rec.get("task") != want_task \
                or _who((rec.get("author") or {}).get("account")) != _who(r["author"]) or rec.get("recordRevision") != r["recordRevision"]:
            p.append(f"{cid}: a listed report's entry differs from its record (schema, task revision, author, record revision)")
    bound = {(r.get("path"), r.get("sha256")): r for r in reports if isinstance(r, dict)}
    xkeys = {"path", "sha256", "author", "published", "firstReport", "position"}
    for x in a.get("crossChecks") if isinstance(a.get("crossChecks"), list) else []:
        if isinstance(x, dict) and ("eligible" in x or "internal" in x or "conflicts" in x):
            p.append(f"{cid}: a cross-check's eligibility is computed from its record, never stored")
        if not (isinstance(x, dict) and set(x) == xkeys and _rel_record_path(x["path"], cid) and HEX64.match(str(x["sha256"]))
                and _text(x["author"]) and DATE.match(str(x["published"])) and x["position"] in POSITIONS
                and isinstance(x["firstReport"], dict)):
            p.append(f"{cid}: a listed cross-check has exactly path, sha256, author, published, firstReport and a position "
                     "(agreement, disagreement, unknown)")
            continue
        fr = x["firstReport"]
        first = bound.get((fr.get("path"), fr.get("sha256")))
        if not first:
            p.append(f"{cid}: a cross-check binds a report listed on the same card (its path and hash)")
        elif _who(first.get("author")) == _who(x["author"]):
            p.append(f"{cid}: a cross-check by the first report's own author")
        rec = _listed(read, x)
        if rec is None:
            p.append(f"{cid}: a listed cross-check's bytes are missing or differ from its SHA-256 ({x['path']})")
        elif rec.get("schema") != "qpcp-tasks/record/c-crosscheck/1" or rec.get("task") != want_task \
                or _who((rec.get("author") or {}).get("account")) != _who(x["author"]) \
                or XPOSITION_FACT.get(rec.get("position")) != x["position"] \
                or {k: (rec.get("firstReport") or {}).get(k) for k in ("path", "sha256")} != {k: fr.get(k) for k in ("path", "sha256")}:
            p.append(f"{cid}: a listed cross-check's entry differs from its record (schema, task revision, author, position, "
                     "first report)")
    return p


def listed_eligible(x, a, read):
    """Whether a listed cross-check is eligible, computed from the bytes of it and of the first report it binds."""
    rec = _listed(read, x) if isinstance(x, dict) else None
    fr = (x or {}).get("firstReport") if isinstance(x, dict) else None
    first = next((r for r in a.get("reports") or [] if isinstance(r, dict) and isinstance(fr, dict)
                  and (r.get("path"), r.get("sha256")) == (fr.get("path"), fr.get("sha256"))), None)
    first_rec = _listed(read, first) if first else None
    return bool(rec and first_rec and crosscheck_eligible(rec, first_rec))


def _t(s):
    from datetime import datetime, timezone
    return datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def assignment_problems(cat, st):
    """The hand assignment record (tasks/assignments.json) against the activation and the policy's limits."""
    p, doc, act = [], st.get("assignments") or {}, st.get("activation") or {}
    if doc.get("schema") != ASSIGN_SCHEMA or not isinstance(doc.get("records"), list):
        return [f"assignments: schema must be {ASSIGN_SCHEMA}, with a list of records"]
    recs, opened, m = doc["records"], opened_ids(cat, st), mapping(st)
    if recs and cat.get("activated") is not True:
        p.append("assignments: no assignment exists before activation")
    keys = {"task", "revision", "issue", "holder", "declaredOperator", "grantedAt", "expiresAt", "disposition",
            "dispositionAt", "submission"}
    hours = LIMITS["reservationHours"]
    stopped = (act.get("stop") or {}).get("stopped")
    by_account, by_operator, by_task = {}, {}, {}
    reserved = queued = 0
    for i, r in enumerate(recs, 1):
        if not (isinstance(r, dict) and set(r) == keys):
            p.append(f"assignments: record {i} has exactly {sorted(keys)}")
            continue
        tag = f"assignments: record {i} ({r['task']}, {r['holder']})"
        rev, num = m.get(r["task"], (None, None))
        if r["task"] not in opened or r["revision"] != rev or r["issue"] != num:
            p.append(f"{tag}: the task is not an opened card at this revision with this issue")
        if not (_text(r["holder"]) and _text(r["declaredOperator"])):
            p.append(f"{tag}: the holder account and the declared operator are both recorded")
        if not (isinstance(r["grantedAt"], str) and TIME.match(r["grantedAt"])
                and isinstance(r["expiresAt"], str) and TIME.match(r["expiresAt"])):
            p.append(f"{tag}: grantedAt and expiresAt are UTC times (YYYY-MM-DDTHH:MM:SSZ)")
        else:
            span = (_t(r["expiresAt"]) - _t(r["grantedAt"])).total_seconds()
            if not 0 < span <= hours * 3600:
                p.append(f"{tag}: a reservation expires after its grant, within {hours} hours")
            if isinstance(act.get("adopted"), str) and r["grantedAt"][:10] < act["adopted"]:
                p.append(f"{tag}: granted before the adoption date")
            if isinstance(stopped, str) and r["grantedAt"] >= stopped:
                p.append(f"{tag}: granted after the stop")
        d = r["disposition"]
        if d not in HOLDING + TERMINAL:
            p.append(f"{tag}: the disposition is one of {', '.join(HOLDING + TERMINAL)}")
        if (d in TERMINAL) != (isinstance(r["dispositionAt"], str) and bool(TIME.match(r["dispositionAt"]))):
            p.append(f"{tag}: a terminal disposition, and only one, records its time")
        if (d in ("awaiting publication", "published")) != bool(COMMENT.match(str(r["submission"] or ""))):
            p.append(f"{tag}: a submitted record links its submission comment, and only a submitted one")
        if d in HOLDING:
            reserved += d == "reserved"
            queued += d == "awaiting publication"
            for table, who in ((by_account, _who(r["holder"])), (by_operator, _who(r["declaredOperator"]))):
                table[who] = table.get(who, 0) + 1
            by_task[r["task"]] = by_task.get(r["task"], 0) + 1
    n = LIMITS["assignmentsPerAccountAndOperator"]
    for who, k in sorted(by_account.items()):
        if k > n:
            p.append(f"assignments: a second assignment for account {who} while one is reserved or awaiting publication")
    for who, k in sorted(by_operator.items()):
        if k > n:
            p.append(f"assignments: a second assignment for known operator {who} while one is reserved or awaiting publication")
    for t, k in sorted(by_task.items()):
        if k > 1:
            p.append(f"assignments: two holders at once on task {t} (a cross-check is granted only after the first report is published)")
    if reserved > LIMITS["reservations"]:
        p.append(f"assignments: more than ten concurrent reservations ({reserved})")
    if queued > LIMITS["queued"]:
        p.append(f"assignments: more than twenty queued records awaiting publication ({queued})")
    budget = (act.get("budget") or {}).get("assignmentsPerOpenedCard")
    per_card = {}
    for r in recs:
        if isinstance(r, dict):
            per_card[r.get("task")] = per_card.get(r.get("task"), 0) + 1
    for t, k in sorted(per_card.items(), key=lambda kv: str(kv[0])):
        if _int(budget) and k > budget:
            p.append(f"assignments: the budget is exhausted for task {t} ({k} assignments; at most {budget} for each opened card)")
    return p


def grant_problems(new, cat, st, step_claimants):
    """Why a proposed manual grant must be refused (empty: it may be granted). `step_claimants` is the complete list
    of accounts holding a lane-A step claim when the grant is made; None means that read was incomplete."""
    p = []
    if step_claimants is None:
        return ["the lane-A step claims were not read completely: no grant"]
    if cat.get("activated") is not True:
        return ["nothing is activated: no grant"]
    if (st.get("activation") or {}).get("stop", {}).get("stopped"):
        p.append("intake is stopped: no grant")
    if not isinstance(new, dict) or new.get("disposition") != "reserved" or new.get("dispositionAt") is not None \
            or new.get("submission") is not None:
        p.append("a new grant is a reservation, with no disposition time and no submission")
    claimants = {_who(a) for a in step_claimants}
    if isinstance(new, dict) and ({_who(new.get("holder")), _who(new.get("declaredOperator"))} & claimants):
        p.append("the account or its known operator holds a lane-A step claim; holding both at once is not allowed")
    # Capacity: every outstanding reservation may become a queued record, so the queue must have room for all of them
    # and for this one: queued records + outstanding reserved reports + 1 <= twenty.
    recs = [r for r in (st.get("assignments") or {}).get("records") or [] if isinstance(r, dict)]
    queued = sum(1 for r in recs if r.get("disposition") == "awaiting publication")
    reserved = sum(1 for r in recs if r.get("disposition") == "reserved")
    if queued + reserved + 1 > LIMITS["queued"]:
        p.append(f"capacity: {queued} queued records + {reserved} outstanding reserved reports + this grant exceeds "
                 f"the queue of twenty")
    after = copy_state(st)
    after["assignments"]["records"] = list(after["assignments"].get("records") or []) + [new]
    before = set(assignment_problems(cat, st))
    p += [x for x in assignment_problems(cat, after) if x not in before]
    return p


def copy_state(st):
    import copy
    return copy.deepcopy(st)


# --- record and batch checks (before publication) --------------------------------------------------------------------

PLACEHOLDER = re.compile(r"<[^<>]{2,}>")


def _strings(v):
    if isinstance(v, dict):
        for x in v.values():
            yield from _strings(x)
    elif isinstance(v, list):
        for x in v:
            yield from _strings(x)
    elif isinstance(v, str):
        yield v


def _keys_missing(tpl, rec, at=""):
    out = []
    if isinstance(tpl, dict):
        if not isinstance(rec, dict):
            return [at or "(record)"]
        for k, v in tpl.items():
            if k in ("template", "about"):
                continue
            if k not in rec:
                out.append(f"{at}{k}")
            elif isinstance(v, dict):
                out += _keys_missing(v, rec[k], f"{at}{k}.")
    return out


def _path_ok(path, cid, allow_url=False):
    if not isinstance(path, str) or ".." in path or path.startswith("/") or "\\" in path:
        return False
    if allow_url and path.startswith("https://"):
        return True
    return not re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", path) and path.startswith(f"tasks/records/{cid}/")


def record_problems(rec, cat, st, first=None):
    """A submitted lane-C record before publication: template complete, task and source bindings, author and
    provenance, paths and hashes, label. A cross-check is checked against `first`, the record of the first report
    it binds: {"path": ..., "sha256": ..., "record": {...}}."""
    p = []
    if not isinstance(rec, dict):
        return ["the record is not a JSON object"]
    kind = {"qpcp-tasks/record/c-report/1": "c-report", "qpcp-tasks/record/c-crosscheck/1": "c-crosscheck"}.get(rec.get("schema"))
    if not kind:
        return ["the record's schema is a lane-C report or cross-check (the only lane this activation opens)"]
    tpl = json.loads((TEMPLATES / f"{kind}.json").read_text(encoding="utf-8"))
    missing = _keys_missing(tpl, rec)
    if missing or rec.get("template") not in (None, False):
        p.append("template incomplete: missing " + ", ".join(missing) if missing else "the record is still marked as a template")
    left = sorted({s for s in _strings(rec) if PLACEHOLDER.search(s)})
    if left:
        p.append(f"template incomplete: placeholders left: {left[:3]}")
    task = rec.get("task") or {}
    cid = task.get("id")
    card = next((c for c in cat.get("cards") or [] if c.get("id") == cid), None)
    if cid not in opened_ids(cat, st) or not card or task.get("revision") != card.get("revision"):
        p.append("task binding: the record names an opened card at its current revision")
    if rec.get("policy") != POLICY or rec.get("label") != LABEL:
        p.append("label: the record carries the policy version and the standing label verbatim")
    srcs = rec.get("sources") if isinstance(rec.get("sources"), list) else []
    csrc = (card or {}).get("source") or {}
    if not srcs or any(s.get("file") != csrc.get("file") or s.get("sha256") != csrc.get("sha256") for s in srcs
                       if isinstance(s, dict)) or not all(isinstance(s, dict) for s in srcs):
        p.append("source binding: every source read is the card's file with the card's SHA-256")
    total = ((cat.get("sources") or {}).get(csrc.get("file")) or {}).get("pdfPages", 0)
    if any(not (isinstance(s, dict) and isinstance(s.get("pdfPages"), list) and s["pdfPages"]
                and all(_int(x) and 1 <= x <= total for x in s["pdfPages"])) for s in srcs):
        p.append("source binding: the pages read are page numbers inside the bound PDF")
    au, ag = rec.get("author") or {}, rec.get("agent") or {}
    if not (_text(au.get("account")) and _text(au.get("declaredOperator")) and au.get("operatorSeparation") == "declared, unverified"
            and isinstance(au.get("internal"), bool)):
        p.append("author: account, declared operator, 'declared, unverified' and internal (true or false) are recorded")
    if not (_text(ag.get("name")) and _text(ag.get("model"))):
        p.append("provenance: the agent and model are declared")
    holds = [r for r in (st.get("assignments") or {}).get("records") or [] if isinstance(r, dict)
             and r.get("task") == cid and r.get("disposition") in HOLDING and _who(r.get("holder")) == _who(au.get("account"))
             and _who(r.get("declaredOperator")) == _who(au.get("declaredOperator"))]
    if not holds:
        p.append("provenance: the author holds the assignment for this task, with the same declared operator")
    for a in rec.get("artifacts") or []:
        if not (isinstance(a, dict) and _path_ok(a.get("path"), cid) and HEX64.match(str(a.get("sha256")))):
            p.append(f"paths and hashes: an artifact lives under tasks/records/{cid}/ with its full SHA-256")
    for a in rec.get("inputs") or []:
        if not (isinstance(a, dict) and _path_ok(a.get("path"), cid, allow_url=True)
                and (HEX64.match(str(a.get("sha256"))) or a.get("sha256") == "unavailable")):
            p.append("paths and hashes: an input is a relative record path or an https URL, with its SHA-256 or 'unavailable'")
    if not (_int(rec.get("recordRevision")) and rec["recordRevision"] >= 1):
        p.append("the record revision is an integer >= 1")
    if kind == "c-report":
        if rec.get("outcome") not in OUTCOMES or not rec.get("steps") \
                or any(s.get("assessment") not in OUTCOMES for s in rec.get("steps") if isinstance(s, dict)):
            p.append(f"the outcome and every step's assessment is one of {', '.join(OUTCOMES)}")
        if (rec.get("claimScope") or {}).get("claimQuote") != ((card or {}).get("claim") or {}).get("quote"):
            p.append("task binding: claimScope.claimQuote is the card's literal claim")
    else:
        fr = rec.get("firstReport") or {}
        frec = (first or {}).get("record") or {}
        if not first or fr.get("path") != first.get("path") or fr.get("sha256") != first.get("sha256") \
                or frec.get("schema") != "qpcp-tasks/record/c-report/1":
            p.append("cross-check: it binds the first report by its exact path and SHA-256")
        elif frec.get("task") != rec.get("task") or [(s.get("file"), s.get("sha256")) for s in frec.get("sources") or []][:1] \
                != [(s.get("file"), s.get("sha256")) for s in srcs][:1]:
            p.append("cross-check: the first report has the same task revision and source hashes")
        elif _who((frec.get("author") or {}).get("account")) == _who(au.get("account")):
            p.append("cross-check: by the first report's own author")
        if rec.get("position") not in XPOSITIONS or not rec.get("reasons"):
            p.append(f"cross-check: the position is one of {', '.join(XPOSITIONS)}, with reasons")
    return p


def crosscheck_eligible(rec, first_rec):
    """Computed, never read from a stored flag: only a literal internal false, no recorded conflict, and an author
    and operator distinct from the first report's make a cross-check eligible."""
    au, fa = (rec or {}).get("author") or {}, (first_rec or {}).get("author") or {}
    conf = (rec or {}).get("conflicts") or {}
    return (au.get("internal") is False
            and all(conf.get(k) == "none known" for k in ("commonControl", "coAuthorship", "actingFor"))
            and _who(au.get("account")) != _who(fa.get("account"))
            and _who(au.get("declaredOperator")) != _who(fa.get("declaredOperator")))


def batch_problems(manifest, cat, st, read=None):
    """The weekly batch manifest before publication. `read(path)` returns a record's bytes (default: from the tree).
    Returns (problems, eligibility): eligibility maps each published cross-check path to the computed answer."""
    read = read or (lambda path: (ROOT / path).read_bytes())
    p, elig = [], {}
    if not isinstance(manifest, dict) or manifest.get("schema") != BATCH_SCHEMA or not isinstance(manifest.get("records"), list):
        return [f"batch: schema must be {BATCH_SCHEMA}, with a list of records"], elig
    if not (isinstance(manifest.get("week"), str) and DATE.match(manifest["week"])):
        p.append("batch: the manifest names its week (YYYY-MM-DD)")
    entries = manifest["records"]
    if len(entries) > LIMITS["queued"]:
        p.append("batch: more than twenty records in one batch")
    keys = {"path", "sha256", "submission", "authorLink", "task", "issueLabels", "disposition"}
    m, loaded = mapping(st), {}
    for i, e in enumerate(entries, 1):
        if isinstance(e, dict) and "eligible" in e:
            p.append(f"batch: entry {i}: eligibility is computed, never entered in the manifest")
            e = {k: v for k, v in e.items() if k != "eligible"}
        if not (isinstance(e, dict) and set(e) == keys):
            p.append(f"batch: entry {i} has exactly {sorted(keys)}")
            continue
        cid = (e["task"] or {}).get("id")
        if not _rel_record_path(e["path"], cid):
            p.append(f"batch: entry {i}: the path is tasks/records/{cid}/<name>.json")
            continue
        try:
            raw = read(e["path"])
        except OSError:
            p.append(f"batch: entry {i}: {e['path']} is missing")
            continue
        if _sha(raw) != e["sha256"]:
            p.append(f"batch: entry {i}: the SHA-256 differs from the record's bytes")
        try:
            rec = json.loads(raw.decode("utf-8"))
        except ValueError:
            p.append(f"batch: entry {i}: the record is not JSON")
            continue
        loaded[(e["path"], e["sha256"])] = rec
        if rec.get("task") != e["task"]:
            p.append(f"batch: entry {i}: the manifest's task revision differs from the record's")
        labels = e["issueLabels"] if isinstance(e["issueLabels"], list) else []
        if TASK_LABEL not in labels or "step" in labels:
            p.append(f"batch: entry {i}: the task issue is labelled {TASK_LABEL}, never step")
        cm = COMMENT.match(str(e["submission"]))
        if not cm or int(cm.group(1)) != m.get(cid, (None, None))[1]:
            p.append(f"batch: entry {i}: the submission link is a comment on the card's own mapped task issue")
        if e["authorLink"] != f"https://github.com/{((rec.get('author') or {}).get('account') or '').lstrip('@')}":
            p.append(f"batch: entry {i}: the author link is the record's author account")
        if e["disposition"] not in ("publish", "reject"):
            p.append(f"batch: entry {i}: the disposition is publish or reject")
    published = {}
    for c in cat.get("cards") or []:
        for r in (c.get("activity") or {}).get("reports") or []:
            published[(r.get("path"), r.get("sha256"))] = None
    for i, e in enumerate(entries, 1):
        if not (isinstance(e, dict) and e.get("disposition") == "publish" and (e.get("path"), e.get("sha256")) in loaded):
            continue
        rec = loaded[(e["path"], e["sha256"])]
        first = None
        if rec.get("schema") == "qpcp-tasks/record/c-crosscheck/1":
            fr = rec.get("firstReport") or {}
            key = (fr.get("path"), fr.get("sha256"))
            in_batch = any(x.get("disposition") == "publish" and (x.get("path"), x.get("sha256")) == key for x in entries
                           if isinstance(x, dict))
            if key in loaded and in_batch:
                first = {"path": key[0], "sha256": key[1], "record": loaded[key]}
            elif key in published:
                try:
                    raw = read(key[0])
                    if _sha(raw) == key[1]:
                        first = {"path": key[0], "sha256": key[1], "record": json.loads(raw.decode("utf-8"))}
                except (OSError, ValueError):
                    first = None
        for x in record_problems(rec, cat, st, first):
            p.append(f"batch: entry {i}: {x}")
        if first is not None:
            elig[e["path"]] = crosscheck_eligible(rec, first["record"])
    return p, elig


CATALOGUE_URL = "https://github.com/qpcpconjecture/qpcp-proofs/blob/main/tasks/catalogue.json"


def serialize(cat):
    return json.dumps(cat, ensure_ascii=False, indent=1) + "\n"


def catalogue_digest(cat):
    """The sha256 of the catalogue's bytes as written (the page names the exact catalogue it was made from)."""
    import hashlib
    return hashlib.sha256(serialize(cat).encode("utf-8")).hexdigest()


def counts(cat):
    """Inventory and workload totals only: cards by lane and state. No outcome is counted."""
    out = {}
    for c in cat.get("cards") or []:
        k = (c.get("lane"), c.get("state"))
        out[k] = out.get(k, 0) + 1
    return out


def facts(c, read=None):
    """The mechanical facts the board shows for a card, and nothing else. Eligibility is read from the record bytes."""
    act = c.get("activity") or {}
    xs = act.get("crossChecks") or []
    pos = {k: sum(1 for x in xs if x.get("position") == k) for k in POSITIONS}
    return {
        "activation": act.get("activation", "not open"),
        "reportsPublished": len(act.get("reports") or []),
        "crossChecksReceived": len(xs),
        "eligibleCrossChecks": sum(1 for x in xs if listed_eligible(x, act, read or read_tree)),
        "reported": pos,
    }


def _e(s):
    return html.escape("" if s is None else str(s), quote=True)


def _pages(src):
    out = []
    for pdf, pr in zip(src.get("pdfPages") or [], src.get("printedPages") or []):
        out.append(f"PDF p. {pdf}" + (f" (printed {pr})" if pr else " (no printed number)"))
    return "; ".join(out)


def _unresolved(c):
    """Definitions this reading did not locate (by their recorded status, never by matching words)."""
    defs = c.get("definitions") or (c.get("question") or {}).get("definitionsNeeded") or []
    return [d.get("term") for d in defs if isinstance(d, dict) and d.get("status") == "unresolved in this reading"]


_not_located = _unresolved


def _tree(v):
    """Any card field as inert nested HTML (escaped text; no links)."""
    if isinstance(v, dict):
        return "<ul>" + "".join(f"<li><b>{_e(k)}</b>: {_tree(x)}</li>" for k, x in v.items()) + "</ul>"
    if isinstance(v, list):
        return "<ul>" + "".join(f"<li>{_tree(x)}</li>" for x in v) + "</ul>" if v else "none"
    return _e(v)


FULL_CARD = (("revision", "Revision"), ("scopeChange", "Scope change"), ("target", "Target (volume, kind, number, PDF page)"),
             ("relatedTargets", "Other statements named"), ("claim", "Claim"), ("subclaims", "Subclaims"),
             ("hypotheses", "Standing hypotheses"), ("definitions", "Definitions"), ("question", "Question"),
             ("computation", "Computation"), ("proof", "Proof and dependency locations"),
             ("excludedContext", "Excluded source context (not part of the work)"),
             ("outOfScopeProvenance", "Out-of-scope provenance (not checked)"), ("reuse", "Reuse"),
             ("boundedScopeNote", "Bounded scope"), ("confirmation", "Confirmation provenance"),
             ("correctionsScreen", "Correction search"), ("candidateReason", "Why candidate"), ("stop", "Stop"))


def _full_card(c):
    items = "".join(f"<dt>{_e(label)}</dt><dd>{_tree(c[k])}</dd>" for k, label in FULL_CARD if k in c and c[k] is not None)
    return f'<details id="{_e(c["id"])}"><summary>full card</summary><dl>{items}</dl></details>'


def _question(c):
    if c["lane"] == "C":
        cl = c.get("claim") or {}
        q = f"“{cl['quote']}”" if cl.get("quote") else "(printed claim not yet transcribed)"
        if (cl.get("formulaTranscription") or {}).get("text"):
            q += f" [transcription from the page image, not a quote: {cl['formulaTranscription']['text']}]"
        if cl.get("scope"):
            q += f" — scope: {cl['scope']}"
        subs = c.get("subclaims") or []
        if subs:
            q += " — subclaims: " + "; ".join(
                f"({s['id']}) " + (f"[{s['role']}] " if s.get("role") else "")
                + (f"“{s['quote']}”" if s.get("quote") else f"{s.get('paraphrase', '')} (paraphrase)") for s in subs)
        nl = _unresolved(c)
        if nl:
            q += " — definitions not located in this reading: " + "; ".join(nl)
        return q
    if c["lane"] == "E":
        q = c.get("question") or {}
        out = f"{q.get('question', '')} (paraphrase of: “{q.get('sourceWording', '')}”)"
        nl = _unresolved(c)
        if nl:
            out += " — definitions not located in this reading: " + "; ".join(nl)
        return out
    comp = c.get("computation") or {}
    return f"“{comp.get('printedQuote', '')}” — {comp.get('formula', '')}"


def _fact_text(f, active=False):
    s = {"not open": "not open" if active else "not open (draft; nothing activated)", "available": "available",
         "claimed": "claimed"}[f["activation"]]
    parts = [s, f"reports published: {f['reportsPublished']}", f"cross-checks received: {f['crossChecksReceived']}"]
    if f["crossChecksReceived"]:
        parts[-1] += f" (eligible: {f['eligibleCrossChecks']})"
        parts.append("reported: " + ", ".join(f"{k} {v}" for k, v in f["reported"].items()))
    return "; ".join(parts)


def issue_url(n):
    return f"{REPO_URL}/issues/{int(n)}"


def open_cards(cat, st):
    """(card, issue number) for each card this activation opens, in rank order."""
    by, m = {c["id"]: c for c in cat.get("cards") or []}, mapping(st)
    return [(by[cid], m[cid][1]) for cid in opened_ids(cat, st)]


def _open_section(cat, st):
    act, opened = st["activation"], open_cards(cat, st)
    items = "".join(
        f'<li><a href="#{_e(c["id"])}">{_e(c["id"])} r{_e(c["revision"])}</a> ({_e(c["source"]["volume"])}): {_e(c["title"])}; '
        f'stop {_e(c["stop"]["minutes"])} min; task issue <a href="{_e(issue_url(n))}">#{_e(n)}</a>; '
        f'{_e(c["activity"]["activation"])}</li>' for c, n in opened)
    return [
        '  <section id="open-now" class="note">',
        f'    <h2>Open by manual reservation ({len(opened)} cards; as of {_e(cat["asOf"])})</h2>',
        f"    <ol>{items}</ol>",
        '    <p id="task-request">How to ask: comment on the card\'s own task issue using '
        f'<a href="{_e(REQUEST_URL)}">the request template</a>. {_e(OWNER.capitalize())} grants each reservation by hand '
        f'and records it in tasks/assignments.json; it expires after {LIMITS["reservationHours"]} hours unless a record is '
        "submitted, and a submitted record holds the account and its known operator until it is published or a terminal "
        "disposition is recorded. One assignment at a time for each account and each known operator; not while holding a "
        "lane-A step claim. Task issues carry the label <span class=\"mono\">research-task</span>; the step bot does not "
        "process them and <span class=\"mono\">/claim</span> does not apply.</p>",
        "  </section>",
    ]


def render(cat, state=None):
    st = state if state is not None else load_state()
    active = cat.get("activated") is True
    n = counts(cat)
    total = len(cat.get("cards") or [])
    issue_of = {c["id"]: num for c, num in open_cards(cat, st)}
    rows = []
    for lane in ("C", "E", "D"):
        for state in STATES:
            cards = [c for c in cat["cards"] if c["lane"] == lane and c["state"] == state]
            if not cards:
                continue
            rows.append(f'  <h2 id="{lane.lower()}-{state}">{_e(LANES[lane])}: {state} ({len(cards)})</h2>')
            rows.append('  <table class="tasks">')
            rows.append("    <thead><tr><th>Lane</th><th>Task</th><th>Source and page</th><th>Question</th>"
                        "<th>Expected output</th><th>State</th></tr></thead>")
            rows.append("    <tbody>")
            for c in cards:
                src = c["source"]
                f = facts(c, st.get("read"))
                state_cell = _e(c["state"]) + "<br>" + _e(_fact_text(f, active))
                if c["id"] in issue_of:
                    state_cell += f'<br><a href="{_e(issue_url(issue_of[c["id"]]))}">task issue #{_e(issue_of[c["id"]])}</a>'
                if c["state"] == "candidate":
                    state_cell += '<br><span class="muted">' + _e(c.get("candidateReason", "")) + "</span>"
                rows.append(
                    "      <tr>"
                    f"<td>{_e(c['lane'])}</td>"
                    f"<td class=\"mono\">{_e(c['id'])} r{_e(c['revision'])}<br><span class=\"muted\">{_e(c['title'])}</span></td>"
                    f"<td>{_e(src['volume'])}, {_e(src['locator'])}<br>{_e(_pages(src))}<br>"
                    f"<a href=\"volumes/{_e(src['file']) if SOURCE_NAME.match(src['file']) else ''}#page={_e(src['pdfPages'][0])}\">{_e(src['file'])}</a>"
                    f"<br><span class=\"mono muted\">sha256 {_e(src['sha256'][:16])}…</span></td>"
                    f"<td>{_e(_question(c))}{_full_card(c)}</td>"
                    f"<td>{_e(c['expectedOutput'])}<br><span class=\"muted\">stop: {_e(c['stop']['minutes'])} min; {_e(c['stop']['rule'])}</span></td>"
                    f"<td>{state_cell}</td>"
                    "</tr>")
            rows.append("    </tbody>")
            rows.append("  </table>")
    totals = "; ".join(f"lane {l}: {n.get((l, 'ready'), 0)} ready, {n.get((l, 'candidate'), 0)} candidate" for l in ("C", "E", "D"))
    excluded = len(cat.get("excludedTargets") or [])
    return "\n".join([
        "<!DOCTYPE html>",
        '<html lang="en">',
        "<head>",
        '<meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width, initial-scale=1">',
        f"<title>Research-task board{'' if active else ' (draft)'} · qpcp-proofs</title>",
        '<link rel="stylesheet" href="assets/site.css">',
        "</head>",
        "<body>",
        '<header id="site-header"></header>',
        '<main class="wrap">',
        f"  <h1>Research-task board{'' if active else ' (draft)'}</h1>",
        f'  <p class="small sans" id="task-totals">Catalogue version {_e(cat["catalogueVersion"])}, policy <span class="mono">{_e(cat["policy"])}</span> ' + (
            (f'(adopted {_e(st["activation"]["adopted"])}: <a href="{_e(st["activation"]["decision"])}">the dated decision</a>). '
             if st["activation"].get("decision") else f'(adopted {_e(st["activation"]["adopted"])}). ')
            if active else "(draft, not in force). ") +
        f"{total} cards: {_e(totals)}. {excluded} archive statements are excluded because a later volume withdraws, refutes or supersedes them. "
        "These are inventory and workload totals, not results.</p>",
        f'  <p class="small sans" id="task-catalogue">As of {_e(cat["asOf"])}. The full data: '
        f'<a href="{_e(CATALOGUE_URL)}">tasks/catalogue.json</a> (schema <span class="mono">{_e(cat["schema"])}</span>, '
        f'catalogue version {_e(cat["catalogueVersion"])}, sha256 <span class="mono">{_e(catalogue_digest(cat))}</span>). '
        f'Each card\'s <i>full card</i> view shows every field. {_e(cat["searchNote"])}</p>',
        '  <section id="task-standing" class="note">',
        f'    <p id="task-label"><b>{_e(cat["label"])}</b></p>',
        "    <ul>",
        ("      <li>Open now, by manual reservation only: " + ", ".join(_e(c["id"]) for c, _ in open_cards(cat, st))
         + '. Every other card on this page is not open. <a href="#task-request">How to ask</a>. '
         "<span class=\"mono\">/claim</span> does not apply to these cards.</li>" if active else
         "      <li>Nothing on this page is open yet: no card is activated, no task issue exists and <span class=\"mono\">/claim</span> does not apply to these cards.</li>"),
        "      <li>A card is <b>ready</b> only when its locator and printed text were confirmed on the page; every other card is a <b>candidate</b> and is not offered.</li>",
        f'      <li id="ready-means">{_e(cat["readyMeans"])}</li>',
        "      <li>Lane D is not open: there is no runner yet, so its cards are candidates only.</li>",
        "      <li>Lane E notes stay within the existing idea-note allowance; a ready E card is not a promise that its note can be published.</li>",
        "      <li>Task records are outside formal admission, the proved and refuted step counts and proof-contribution credit. The board shows only mechanical facts: not open, available, claimed, reports published, cross-checks received, and reported agreement, disagreement or unknown.</li>",
        "      <li>Quoted text is the manuscripts' own; everything else is a paraphrase. The manuscripts are unreviewed archive material.</li>",
        "    </ul>",
        "  </section>",
        *(_open_section(cat, st) if active else []),
        *rows,
        "</main>",
        '<footer id="site-footer"></footer>',
        '<script src="assets/site.js"></script>',
        '<script>window.QPCP.chrome("research.html");</script>',
        "</body>",
        "</html>",
        "",
    ])


AGENTS_ENTRY = re.compile(r'    <li id="not-open-board">.*?</li>\n', re.S)
INACTIVE_ENTRY = (
    '    <li id="not-open-board"><b>The research-task board.</b> It is not open, and it assigns no work. Its page, '
    '<a href="tasks.html" id="task-board-link">the research-task board (inactive; assigns no work)</a>, shows a draft '
    'catalogue in which no card is activated and none is open; <span class="mono">/claim</span> does not apply to its cards.</li>\n')


def agents_entry(cat, st):
    """The agents page's board entry, from the same state as the board page. Before activation: unchanged."""
    if cat.get("activated") is not True:
        return INACTIVE_ENTRY
    opened = open_cards(cat, st)
    cards = ", ".join(f'<a href="tasks.html#{_e(c["id"])}">{_e(c["id"])}</a> (task issue #{_e(num)})' for c, num in opened)
    return (
        f'    <li id="not-open-board"><b>The research-task board.</b> Only {len(opened)} of its cards are open, each by a '
        f"manual reservation: {cards}. Every other card is not open. To ask for one, see "
        '<a href="tasks.html#task-request">how to ask</a>: a comment on the card\'s own task issue, granted by hand by the '
        'maintainer; <span class="mono">/claim</span> does not apply and the claims bot ignores task issues. Its page, '
        f'<a href="tasks.html" id="task-board-link">the research-task board ({len(opened)} cards open by manual reservation)</a>, '
        "shows every card.</li>\n")


RESEARCH_PAGE = ROOT / "docs" / "research.html"
RESEARCH_ENTRY = re.compile(r'  <p class="small sans" id="task-board-link">.*?</p>\n', re.S)
INACTIVE_RESEARCH = (
    '  <p class="small sans" id="task-board-link">Separately: the <a href="tasks.html">research-task board (draft, not open)</a>\n'
    "    lists archive claims and questions catalogued as possible future tasks. It is an inactive draft: no task is open,\n"
    "    and it is outside every count.</p>\n")


def research_entry(cat, st):
    """The research page's paragraph about the board, from the board's state. Before activation: unchanged."""
    if cat.get("activated") is not True:
        return INACTIVE_RESEARCH
    n = len(opened_ids(cat, st))
    return (
        f'  <p class="small sans" id="task-board-link">Separately: the <a href="tasks.html">research-task board ({n} cards open '
        "by manual reservation)</a>\n"
        f"    lists archive claims and questions catalogued as possible future tasks. Only {n} of its cards are open, each by\n"
        "    a manual reservation; every other card is not open, and the board is outside every count.</p>\n")


def render_research(cat, st, page):
    """docs/research.html with its board paragraph replaced (the only part of that page this script writes)."""
    if len(RESEARCH_ENTRY.findall(page)) != 1:
        raise ValueError("docs/research.html must hold exactly one task-board-link paragraph")
    return RESEARCH_ENTRY.sub(lambda _: research_entry(cat, st), page, count=1)


def render_agents(cat, st, page):
    """docs/agents.html with its board entry replaced (the only part of that page this script writes)."""
    if len(AGENTS_ENTRY.findall(page)) != 1:
        raise ValueError("docs/agents.html must hold exactly one not-open-board entry")
    return AGENTS_ENTRY.sub(lambda _: agents_entry(cat, st), page, count=1)


SITE = "https://qpcpconjecture.github.io/qpcp-proofs/"


def issue_title(c):
    return f"Research task {c['id']} r{c['revision']}: {c['title']}"


NOT_OPEN_HEAD = "**NOT OPEN: pending activation.**"


def issue_text(c, cat, st=None):
    """The task issue's text. Before activation (or for a card not opened) it is headed NOT open pending activation;
    the maintainer creates the issue with that text, and replaces the heading with the opened one at activation."""
    st = st if st is not None else load_state()
    src, rev = c["source"], c["revision"]
    if c["id"] in opened_ids(cat, st):
        head = (f"**Open by manual reservation** under the adoption of {st['activation']['adopted']}: "
                f"`tasks/issues.json` on main maps this issue to {c['id']} revision {rev}. Ask before starting work.")
    else:
        head = (f"{NOT_OPEN_HEAD} This issue is not open for work. It opens only when the maintainer's dated "
                f"activation decision is published and `tasks/issues.json` on main maps this issue to {c['id']} revision {rev}. "
                "Until then, do not ask for a reservation here and do not start work.")
    return "\n".join([
        f"# {issue_title(c)}",
        "",
        head,
        "",
        f"- **Full card:** {SITE}tasks.html#{c['id']} (data: {CATALOGUE_URL}, card {c['id']}, revision {rev}).",
        f"- **Source:** `{src['file']}` ({src['volume']}), {src['locator']}; {_pages(src)}.",
        f"- **Source SHA-256:** `{src['sha256']}`",
        f"- **Policy:** `{POLICY}`, {REPO_URL}/blob/main/tasks/policy/qpcp-tasks-1-archival.md, "
        f"adopted by {REPO_URL}/blob/main/tasks/policy/qpcp-tasks-1-adoption.md (in force only from its dated decision).",
        f"- **Report template:** {REPO_URL}/blob/main/tasks/templates/c-report.json "
        f"(cross-check: {REPO_URL}/blob/main/tasks/templates/c-crosscheck.json).",
        f"- **Time stop:** {c['stop']['minutes']} minutes. {c['stop']['rule']}",
        f"- **Standing label:** {LABEL}",
        f"- **How to ask and submit:** {REQUEST_URL}. {OWNER.capitalize()} grants reservations by hand. "
        f"This issue is labelled `{TASK_LABEL}`, never `step`, so the claims bot ignores it and `/claim` does nothing here.",
        "",
        f"Scope: {(c.get('claim') or {}).get('scope', '')}",
        "",
        "A card points to a passage of an unreviewed manuscript. It is not a result, and a report on it is an agent's "
        "assessment, outside formal admission, the step counts and proof-contribution credit.",
        "",
    ])


def issue_texts(cat, st):
    """{file name: text} for every ranked card."""
    by = {c["id"]: c for c in cat.get("cards") or []}
    return {f"{r['task']}.md": issue_text(by[r["task"]], cat, st) for r in (st.get("activation") or {}).get("ranked") or []}


def _read_json_arg(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def main(argv):
    args = argv[1:]
    if args == ["check"]:
        p = problems(load())
        for x in p:
            print(f"PROBLEM: {x}")
        print("VALID" if not p else f"INVALID: {len(p)} problem(s)")
        return 0 if not p else 1
    if args in (["render"], ["render", "--write"]):
        cat = load()
        p = problems(cat)
        if p:
            print(f"refusing to render: {len(p)} problem(s); run `check`", file=sys.stderr)
            return 1
        st = load_state()
        out = render(cat, st)
        if args[-1] == "--write":
            PAGE.write_text(out, encoding="utf-8")
            AGENTS_PAGE.write_text(render_agents(cat, st, AGENTS_PAGE.read_text(encoding="utf-8")), encoding="utf-8")
            RESEARCH_PAGE.write_text(render_research(cat, st, RESEARCH_PAGE.read_text(encoding="utf-8")), encoding="utf-8")
        else:
            sys.stdout.write(out)
        return 0
    if args in (["issue-text"], ["issue-text", "--write"]):
        texts = issue_texts(load(), load_state())
        if args[-1] == "--write":
            ISSUE_TEXT_DIR.mkdir(exist_ok=True)
            for name, t in texts.items():
                (ISSUE_TEXT_DIR / name).write_text(t, encoding="utf-8")
        else:
            for name, t in texts.items():
                print(f"===== {name}\n{t}")
        return 0
    if len(args) == 3 and args[0] == "check-grant":
        # check-grant <proposed assignment record.json> <lane-A step claimants.json: a complete list of accounts>
        claimants = _read_json_arg(args[2])
        p = grant_problems(_read_json_arg(args[1]), load(), load_state(), claimants if isinstance(claimants, list) else None)
    elif len(args) in (2, 4) and args[0] == "check-record":
        # check-record <record.json> [--first <first report path in tasks/records/...>]
        first = None
        if len(args) == 4 and args[2] == "--first":
            raw = (ROOT / args[3]).read_bytes()
            first = {"path": args[3], "sha256": _sha(raw), "record": json.loads(raw.decode("utf-8"))}
        p = record_problems(_read_json_arg(args[1]), load(), load_state(), first)
    elif len(args) == 2 and args[0] == "check-batch":
        p, elig = batch_problems(_read_json_arg(args[1]), load(), load_state())
        for path, ok in sorted(elig.items()):
            print(f"cross-check {path}: {'eligible' if ok else 'not eligible (internal, conflicted or same author/operator)'}")
    else:
        print(__doc__)
        return 2
    for x in p:
        print(f"REFUSED: {x}")
    print("OK" if not p else f"REFUSED: {len(p)} problem(s)")
    return 0 if not p else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
