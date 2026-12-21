#!/usr/bin/env python3
"""The research-task board: validate tasks/catalogue.json and render docs/tasks.html from it.

  python3 -I scripts/task_board.py check            problems in the catalogue (exit 1 if any)
  python3 -I scripts/task_board.py render           print the page
  python3 -I scripts/task_board.py render --write   write docs/tasks.html, the board heading and entry of
                                                    docs/agents.html, the board paragraph of docs/research.html, the
                                                    title and status of tasks/README.md and the generated operating
                                                    values in the adoption text and tasks/REQUEST.md
  python3 -I scripts/task_board.py issue-text [--write]               the task-issue texts (tasks/issue-text/)
  python3 -I scripts/task_board.py check-grant <grant.json> <lane-A-claims.json>
                                                    may this manual reservation be granted? (exit 1: refused)
                                                    claims: {"readAt": UTC time, "complete": true, "claimants": [...]}
  python3 -I scripts/task_board.py check-record <record.json>        a submitted record, before publication
  python3 -I scripts/task_board.py check-batch <manifest.json>       the weekly batch, before publication

Activation (tasks/activation.json, issues.json, assignments.json, operators.json): a card can be requested only
when the catalogue is activated, the maintainer's opening authority is recorded and in effect, and the one shared
availability decision says it is available (not stopped, spent, held or claimed). These are manual checks of the
snapshots given: nothing is fetched or watched, and the claims bot does not stop a task holder from later claiming a
lane-A step.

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
ACTIVATION = ("not open", "pending authority", "available", "claimed", "held", "spent", "stopped")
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
# Activation: the adoption, the opening authority, the task-to-issue mapping, the hand assignment ledger and the
# publication-batch history.
#
# Phases. "inactive": the draft (catalogue.activated false). "prepared": the catalogue is activated with its adoption
# date proposed, the batch chosen and the issues mapped, but no opening authority is recorded: nothing is offered.
# "pending": the authority is recorded but its effective instant is after the snapshot. "open": the authority is in
# effect at the snapshot. Only "open" yields open labels, open issue text and grants.
#
# One availability decision (availability()) serves the validator, the grant check, the board, the agents entry,
# the research paragraph, the README status and the issue texts: not open, pending authority, stopped, held, claimed,
# spent or available, each with its reason.
#
# These are manual snapshot checks. They read only the files and snapshots they are given, fetch nothing and watch
# nothing: the claims bot does not stop a task holder from later claiming a lane-A step.

ACTIVATION_FILE = ROOT / "tasks" / "activation.json"
ISSUES_FILE = ROOT / "tasks" / "issues.json"
ASSIGNMENTS_FILE = ROOT / "tasks" / "assignments.json"
OPERATORS_FILE = ROOT / "tasks" / "operators.json"
POLICY_FILE = ROOT / "tasks" / "policy" / "qpcp-tasks-1-archival.md"
ADOPTION_FILE = ROOT / "tasks" / "policy" / "qpcp-tasks-1-adoption.md"
REQUEST_FILE = ROOT / "tasks" / "REQUEST.md"
README_FILE = ROOT / "tasks" / "README.md"
ISSUE_TEXT_DIR = ROOT / "tasks" / "issue-text"
TEMPLATES = ROOT / "tasks" / "templates"
STEP_ISSUES = ROOT / "step-issues.json"
MAINTAINERS_FILE = ROOT / "maintainers.json"
AGENTS_PAGE = ROOT / "docs" / "agents.html"
REPO_URL = "https://github.com/qpcpconjecture/qpcp-proofs"
REQUEST_URL = REPO_URL + "/blob/main/tasks/REQUEST.md"
TASK_LABEL = "research-task"  # never "step": the claims bot answers only issues labelled step
ACT_SCHEMA, ISSUES_SCHEMA = "qpcp-tasks/activation/2", "qpcp-tasks/issues/1"
ASSIGN_SCHEMA, BATCH_SCHEMA = "qpcp-tasks/assignments/2", "qpcp-tasks/batch/2"
OPERATORS_SCHEMA = "qpcp-tasks/operators/1"
REPORT_SCHEMA, XCHECK_SCHEMA = "qpcp-tasks/record/c-report/2", "qpcp-tasks/record/c-crosscheck/2"
OWNER = "the maintainer"
LIMITS = {"assignmentsPerAccountAndOperator": 1, "reservations": 10, "queued": 20, "laneAClaimAtTheSameTime": False,
          "reservationHours": 72}
BUDGET_KEYS = ("assignmentsPerOpenedCard", "weeklyBatches", "recordsPerBatch", "curatorMinutesPerWeek", "responseDays",
               "cleanupWeeks")
MIN_BATCH = 3
CLAIMS_FRESH_SECONDS = 3600  # a lane-A claims read older than this at the grant is stale
HOLDING = ("reserved", "awaiting publication")  # both hold the account and its operator (policy section 8)
TERMINAL = ("published", "rejected", "withdrawn", "lapsed")
PURPOSES = ("first report", "cross-check")
DATE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
TIME = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")
GRANT_ID = re.compile(r"^G-\d{4}$")
COMMENT = re.compile(r"^https://github\.com/qpcpconjecture/qpcp-proofs/issues/(\d+)#issuecomment-\d+$")
RECORD_PATH = re.compile(r"^tasks/records/((?:C|D|E)-[A-Z0-9-]+)/[A-Za-z0-9][A-Za-z0-9._-]*$")
BATCH_PATH = re.compile(r"^tasks/batches/\d{4}-\d{2}-\d{2}(-cleanup)?\.json$")
ADOPTED_LINE = re.compile(r"^\*\*Adopted on:\*\* (.*)$", re.M)
BATCH_LINE = re.compile(r"^\*\*First batch:\*\* (.*)$", re.M)
BLANK_DATE = "____ (left blank until the maintainer's dated decision)"
BLANK_BATCH = "____ (the first N cards of the ranked list in tasks/activation.json, N at least three, fixed by the dated decision)"
OUTCOMES = ("support", "gap", "error", "unable-to-assess")
XPOSITIONS = ("agree", "disagree", "unable-to-assess")
XPOSITION_FACT = {"agree": "agreement", "disagree": "disagreement", "unable-to-assess": "unknown"}
DEP_STATUS = ("read and used", "taken as given", "not located")
ACT_KEYS = {"schema", "status", "policy", "policySha256", "adoptionText", "adopted", "opening", "snapshotAt", "owner",
            "lanes", "limits", "budget", "stop", "holds", "batches", "minimumBatch", "opened", "ranked"}
GEN_BEGIN = "<!-- operating values: generated by scripts/task_board.py from tasks/activation.json; do not edit by hand -->"
GEN_END = "<!-- end of generated operating values -->"
GEN_BLOCK = re.compile(re.escape(GEN_BEGIN) + r"\n(.*?)\n" + re.escape(GEN_END), re.S)


def _load_json(path, default):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default


def read_tree(path):
    """A file's bytes from this tree (records, artifacts and batch manifests live under tasks/)."""
    return (ROOT / path).read_bytes()


def load_state():
    """The committed activation state and the texts it binds. `read` reads retained files (records, batches)."""
    return {
        "activation": _load_json(ACTIVATION_FILE, {}),
        "issues": _load_json(ISSUES_FILE, {}),
        "assignments": _load_json(ASSIGNMENTS_FILE, {}),
        "operators": _load_json(OPERATORS_FILE, {}),
        "adoptionText": ADOPTION_FILE.read_text(encoding="utf-8") if ADOPTION_FILE.exists() else "",
        "requestText": REQUEST_FILE.read_text(encoding="utf-8") if REQUEST_FILE.exists() else "",
        "readmeText": README_FILE.read_text(encoding="utf-8") if README_FILE.exists() else "",
        "policyBytes": POLICY_FILE.read_bytes() if POLICY_FILE.exists() else b"",
        "stepIssueNumbers": set((_load_json(STEP_ISSUES, {}).get("steps") or {}).values()),
        "maintainerIds": {m.get("id") for m in _load_json(MAINTAINERS_FILE, []) if isinstance(m, dict)},
        "read": None,
    }


def _sha(b):
    import hashlib
    return hashlib.sha256(b).hexdigest()


def _who(s):
    """An account or operator name, compared case-insensitively and without a leading @."""
    return s.strip().lstrip("@").casefold() if isinstance(s, str) else None


def _int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def _t(s):
    from datetime import datetime, timezone
    return datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def _time(v):
    return isinstance(v, str) and bool(TIME.match(v))


def _reader(st):
    return st.get("read") or read_tree


def mapping(st):
    """task id -> (revision, issue number or None), from the trusted mapping file only."""
    return {e.get("task"): (e.get("revision"), e.get("issue")) for e in (st.get("issues") or {}).get("tasks") or []
            if isinstance(e, dict)}


def opened_ids(cat, st):
    """The task ids in the adopted batch: the first `opened` ranked cards, once the catalogue is activated. Being in the
    batch is not being requestable: see availability()."""
    act = st.get("activation") or {}
    if cat.get("activated") is not True or not _int(act.get("opened")):
        return []
    return [r.get("task") for r in (act.get("ranked") or [])[:act["opened"]] if isinstance(r, dict)]


def records(st):
    return [r for r in (st.get("assignments") or {}).get("records") or [] if isinstance(r, dict)]


# --- the operating text, generated from the values the validator checks ------------------------------------------

def operating_text(act):
    """The operating values as prose, generated from tasks/activation.json (the adoption text and REQUEST.md carry it
    verbatim, so their figures cannot disagree with the settings)."""
    lim, b = act.get("limits") or {}, act.get("budget") or {}
    g = lambda k: b.get(k, "?")
    return "\n".join([
        f"- **At most {lim.get('assignmentsPerAccountAndOperator', '?')} assignment at a time** for each account and for "
        "each known operator, counting one whose record awaits publication.",
        f"- **Reservations:** at most {lim.get('reservations', '?')} at once. **Queue:** at most {lim.get('queued', '?')} "
        "records awaiting publication, and a grant needs room in the queue for itself and every outstanding reservation "
        f"(queued + reserved + 1 <= {lim.get('queued', '?')}).",
        "- **No lane-A step claim at the same time** as a task assignment, for the account or its known operator.",
        f"- **A reservation lasts up to {lim.get('reservationHours', '?')} hours** from its grant, unless a record is "
        "submitted before it ends; the card's own time stop limits the work itself. Timeliness is judged by the "
        "submission's own time, not by when it is processed.",
        f"- **Budget:** at most {g('assignmentsPerOpenedCard')} grants for each opened card in this pilot, every grant "
        "counted (a lapsed or withdrawn grant too); a card whose grants are used is shown as spent. At most "
        f"{g('weeklyBatches')} weekly publication batches of at most {g('recordsPerBatch')} records each.",
        f"- **Curator time:** {OWNER} budgets {g('curatorMinutesPerWeek')} minutes a week for reading records and answers "
        f"a request within {g('responseDays')} days; a batch holds no more records than that time allows, whatever the "
        "count cap, and no new grant is made while that time or the response target cannot be met.",
        "- **What stops intake:** a stop the maintainer records; the last weekly batch above being published (the stop "
        "is then latched); or every opened card being spent. After a stop no grant is made.",
        f"- **Reports still owed after the stop** are settled by {OWNER} within {g('cleanupWeeks')} weeks of the stop, "
        "in at most one cleanup batch that grants nothing new. A report submitted on time is either published, rejected "
        "with its reason, or kept on a dated hold that names its owner and its next action; it is never recorded as "
        "lapsed or withdrawn to clear the queue. A grant is recorded as lapsed only when its reservation ends with no "
        "timely submission, and as withdrawn only when its holder withdraws it.",
    ])


def _gen_block_problem(text, act, what):
    m = GEN_BLOCK.search(text or "")
    if not m or m.group(1) != operating_text(act):
        return [f"activation: {what} must carry the generated operating values, unchanged (render --write regenerates them)"]
    return []


def with_operating_text(text, act):
    """Replace the generated block in a text by the values from the activation record."""
    if len(GEN_BLOCK.findall(text)) != 1:
        raise ValueError("expected exactly one generated operating-values block")
    return GEN_BLOCK.sub(lambda _: f"{GEN_BEGIN}\n{operating_text(act)}\n{GEN_END}", text, count=1)


# --- phases, the stop and availability ----------------------------------------------------------------------------

def phase(cat, st, at=None):
    """inactive, prepared (no opening authority), pending (authority not yet effective at `at`) or open."""
    act = st.get("activation") or {}
    if cat.get("activated") is not True:
        return "inactive"
    op = act.get("opening")
    if not isinstance(op, dict) or not _time(op.get("effectiveAt")):
        return "prepared"
    at = at if at is not None else act.get("snapshotAt")
    if not _time(at) or at < op["effectiveAt"]:
        return "pending"
    return "open"


def stop_state(st, at=None):
    """(stopped?, reason) at `at` (default: the snapshot): the maintainer's recorded stop, or the latched stop after the
    last weekly batch."""
    act = st.get("activation") or {}
    at = at if at is not None else act.get("snapshotAt")
    stop, budget = act.get("stop") or {}, act.get("budget") or {}
    if _time(stop.get("stopped")) and _time(at) and stop["stopped"] <= at:
        return True, "intake is stopped (" + (stop.get("reason") or "recorded stop") + f", {stop['stopped']})"
    weekly = [b for b in act.get("batches") or [] if isinstance(b, dict) and not b.get("cleanup")
              and _time(b.get("publishedAt")) and _time(at) and b["publishedAt"] <= at]
    if _int(budget.get("weeklyBatches")) and len(weekly) >= budget["weeklyBatches"]:
        return True, f"intake is stopped (the last of {budget['weeklyBatches']} weekly batches is published)"
    return False, ""


def _granted_by(st, cid, at):
    return [r for r in records(st) if r.get("task") == cid and _time(r.get("grantedAt")) and (at is None or r["grantedAt"] <= at)]


def availability(cat, st, cid, at=None):
    """The one decision about a card, shared by every check and display: (state, reason)."""
    act = st.get("activation") or {}
    at = at if at is not None else act.get("snapshotAt")
    if cat.get("activated") is not True:
        return "not open", "nothing is activated"
    if cid not in opened_ids(cat, st):
        return "not open", "not in the opened batch"
    ph = phase(cat, st, at)
    if ph == "prepared":
        return "pending authority", "prepared, but the maintainer's dated opening authority is not recorded"
    if ph == "pending":
        return "pending authority", f"opens at {act['opening']['effectiveAt']}"
    stopped, why = stop_state(st, at)
    if stopped:
        return "stopped", why
    hold = (act.get("holds") or {}).get(cid)
    if hold:
        return "held", f"held by the maintainer: {hold}"
    grants = _granted_by(st, cid, at)
    holding = [r for r in grants if r.get("disposition") in HOLDING]
    if holding:
        return "claimed", f"held under grant {holding[-1].get('id')}"
    budget = (act.get("budget") or {}).get("assignmentsPerOpenedCard")
    if _int(budget) and len(grants) >= budget:
        return "spent", f"all {budget} grants for this card in this pilot are used"
    return "available", ""


def requestable(cat, st, at=None):
    return [cid for cid in opened_ids(cat, st) if availability(cat, st, cid, at)[0] == "available"]


def snapshot(cat, st, at):
    """The catalogue and state with the snapshot moved to `at` and every opened card's stored state recomputed."""
    import copy
    cat, st = copy.deepcopy(cat), copy_state(st)
    st["activation"]["snapshotAt"] = at
    for c in cat.get("cards") or []:
        if c.get("id") in opened_ids(cat, st) and isinstance(c.get("activity"), dict):
            c["activity"]["activation"] = availability(cat, st, c["id"], at)[0]
    if st.get("readmeText") and README_HEAD.match(st["readmeText"]):
        st["readmeText"] = render_readme(cat, st, st["readmeText"])
    return cat, st


def copy_state(st):
    import copy
    read = st.get("read")
    out = copy.deepcopy({k: v for k, v in st.items() if k != "read"})
    out["read"] = read
    return out


# --- the operator relation -----------------------------------------------------------------------------------------

def operator_relation(st):
    """account -> set of declared operators, from tasks/operators.json and every ledger row; and the shared-control
    groups. Declared, not verified."""
    rel = {}
    for acc, e in ((st.get("operators") or {}).get("accounts") or {}).items():
        if isinstance(e, dict):
            rel.setdefault(_who(acc), set()).add(_who(e.get("operator")))
    for r in records(st):
        rel.setdefault(_who(r.get("holder")), set()).add(_who(r.get("declaredOperator")))
    groups = [{_who(a) for a in g.get("accounts") or []} for g in (st.get("operators") or {}).get("sharedControl") or []
              if isinstance(g, dict)]
    return rel, groups


def current_operators(st, account):
    """The operator(s) on record for an account now: its maintained entry in tasks/operators.json, which settles any
    earlier disagreement, or else every operator its ledger rows declared (more than one is an unresolved conflict)."""
    entry = ((st.get("operators") or {}).get("accounts") or {})
    for acc, e in entry.items():
        if _who(acc) == _who(account) and isinstance(e, dict):
            return {_who(e.get("operator"))}
    return {_who(r.get("declaredOperator")) for r in records(st) if _who(r.get("holder")) == _who(account)}


def _occupancy(st, row, at):
    """The operators a grant occupies at instant `at`: the operator its row declared (its provenance, never rewritten),
    and the account's operator in tasks/operators.json if that entry was recorded by `at`. A correction therefore never
    releases capacity an outstanding grant holds; it adds the corrected operator to it."""
    ops = {_who(row.get("declaredOperator"))}
    for acc, e in ((st.get("operators") or {}).get("accounts") or {}).items():
        if _who(acc) == _who(row.get("holder")) and isinstance(e, dict) and _time(e.get("recordedAt")) and e["recordedAt"] <= at:
            ops.add(_who(e.get("operator")))
    return ops


def control_components(st, at=None, extra=()):
    """The recorded control relation as complete connected groups, the same whatever order its records are in.

    Accounts and operators are the nodes. Each link takes effect from its own recorded time and is never rewritten: a
    ledger row links its holder to the operator it declared (from grantedAt); an entry in tasks/operators.json links
    an account to its operator (from recordedAt); a shared-control record links all its accounts (from recordedAt).
    `at` (None: every record) is the instant the relation is read at; `extra` adds (account, operator) links being
    considered, such as a proposed grant's or a lane-A claimant's declaration. Two records that share an account
    (`[a, b]` and `[b, c]`) therefore put a, b and c in one group. Returns a function giving each node's group."""
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def link(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[max(ra, rb, key=repr)] = min(ra, rb, key=repr)

    def due(t):
        return at is None or (_time(t) and t <= at)

    for r in records(st):
        if isinstance(r, dict) and _text(r.get("holder")) and _text(r.get("declaredOperator")) and due(r.get("grantedAt")):
            link(("account", _who(r["holder"])), ("operator", _who(r["declaredOperator"])))
    for acc, e in ((st.get("operators") or {}).get("accounts") or {}).items():
        if isinstance(e, dict) and _text(e.get("operator")) and due(e.get("recordedAt")):
            link(("account", _who(acc)), ("operator", _who(e["operator"])))
    for g in (st.get("operators") or {}).get("sharedControl") or []:
        if isinstance(g, dict) and due(g.get("recordedAt")):
            members = [("account", _who(m)) for m in g.get("accounts") or [] if _text(m)]
            for m in members[1:]:
                link(members[0], m)
    for acc, op in extra:
        if _text(acc) and _text(op):
            link(("account", _who(acc)), ("operator", _who(op)))
    return find


def control_group(st, account, operator, at=None):
    """The accounts in the same complete control group as (account, operator), read at `at` (None: every record)."""
    find = control_components(st, at, [(account, operator)])
    me = find(("account", _who(account)))
    names = {n for (kind, n) in list(_nodes(st)) + [("account", _who(account))] if kind == "account"}
    return {n for n in names if find(("account", n)) == me}


def _nodes(st):
    """Every account and operator node named anywhere in the recorded relation."""
    out = set()
    for r in records(st):
        if isinstance(r, dict):
            out |= {("account", _who(r.get("holder"))), ("operator", _who(r.get("declaredOperator")))}
    for acc, e in ((st.get("operators") or {}).get("accounts") or {}).items():
        out.add(("account", _who(acc)))
        if isinstance(e, dict):
            out.add(("operator", _who(e.get("operator"))))
    for g in (st.get("operators") or {}).get("sharedControl") or []:
        if isinstance(g, dict):
            out |= {("account", _who(m)) for m in g.get("accounts") or []}
    return out


def _same_control(st, a, b, at, extra=()):
    """Whether accounts a and b are in one complete control group read at `at`."""
    find = control_components(st, at, extra)
    return find(("account", _who(a))) == find(("account", _who(b)))


def _operators_problems(st):
    p, doc = [], st.get("operators") or {}
    if doc.get("schema") != OPERATORS_SCHEMA or not isinstance(doc.get("accounts"), dict) \
            or not isinstance(doc.get("sharedControl"), list):
        return [f"operators: schema must be {OPERATORS_SCHEMA}, with accounts and sharedControl"]
    for acc, e in doc["accounts"].items():
        if not (isinstance(e, dict) and _text(e.get("operator")) and _time(e.get("recordedAt")) and _text(e.get("source"))):
            p.append(f"operators: {acc} records its declared operator, when it was recorded and its source")
    for g in doc["sharedControl"]:
        if not (isinstance(g, dict) and isinstance(g.get("accounts"), list) and len(g["accounts"]) >= 2
                and _time(g.get("recordedAt")) and _text(g.get("note"))):
            p.append("operators: a shared-control group lists two or more accounts, when it was recorded and a note")
    rel, _ = operator_relation(st)
    for acc, _ops in sorted(rel.items(), key=lambda kv: str(kv[0])):
        ops = current_operators(st, acc)
        if len(ops) > 1:
            p.append(f"operators: conflicting declared operators for account {acc}: {sorted(map(str, ops))} (hold until the "
                     "maintainer records the account's operator in tasks/operators.json)")
    return p


# --- the activation record ------------------------------------------------------------------------------------------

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


def _opening_problems(cat, st, act, ids):
    """The recorded opening authority: its comment URL, author id, UTC instant, exact text (by digest) and effective
    instant. A syntactically valid record is not an authenticated receipt: the maintainer keeps the actual comment."""
    op, m = act.get("opening"), mapping(st)
    keys = {"url", "authorId", "at", "text", "textSha256", "effectiveAt"}
    if not (isinstance(op, dict) and set(op) == keys):
        return [f"activation: the opening authority has exactly {sorted(keys)}"]
    p = []
    if not COMMENT.match(str(op["url"])):
        p.append("activation: the opening authority's url is the maintainer's dated issue comment")
    if not (_int(op["authorId"]) and op["authorId"] in (st.get("maintainerIds") or set())):
        p.append("activation: the opening authority's author id is a maintainer id from maintainers.json")
    if not (_time(op["at"]) and _time(op["effectiveAt"]) and op["effectiveAt"] >= op["at"]):
        p.append("activation: the opening authority has its UTC instant and an effective instant no earlier")
    if not (isinstance(op["text"], str) and _sha(op["text"].encode("utf-8")) == op["textSha256"]):
        p.append("activation: the opening authority's textSha256 is the digest of its exact text")
    else:
        need = [POLICY] + [f"{cid} r{m.get(cid, (None,))[0]}" for cid in ids] + [f"#{m.get(cid, (None, None))[1]}" for cid in ids]
        missing = [w for w in need if w not in op["text"]]
        if missing:
            p.append(f"activation: the opening authority's text names the policy, each opened card's revision and its issue; "
                     f"missing {missing[:4]}")
    if _time(op.get("at")) and act.get("adopted") != op["at"][:10]:
        p.append("activation: the adoption date is the date of the opening authority")
    return p


def activation_problems(cat, st):
    """The catalogue's activation state against the adoption, the authority, the mapping and the ledger."""
    p = []
    act, iss = st.get("activation") or {}, st.get("issues") or {}
    active = cat.get("activated") is True
    by = {c.get("id"): c for c in cat.get("cards") or [] if isinstance(c, dict)}
    if act.get("schema") != ACT_SCHEMA or set(act) != ACT_KEYS:
        p.append(f"activation: schema must be {ACT_SCHEMA}, with exactly {sorted(ACT_KEYS)}")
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
    if set(budget) != set(BUDGET_KEYS) or not all(_int(budget[k]) and budget[k] >= 1 for k in BUDGET_KEYS) \
            or budget.get("recordsPerBatch") > LIMITS["queued"]:
        p.append(f"activation: the budget has exactly {list(BUDGET_KEYS)}, positive integers, at most twenty records a batch")
    if set(stop) != {"stopped", "reason"} or not (stop.get("stopped") is None or _time(stop.get("stopped"))) \
            or (stop.get("stopped") is None) != (stop.get("reason") is None):
        p.append("activation: the stop has stopped (null or a UTC time) and its reason (null with it)")
    holds = act.get("holds")
    if not (isinstance(holds, dict) and all(k in opened_ids(cat, st) and _text(v) for k, v in holds.items())):
        p.append("activation: holds map an opened card to the maintainer's reason")
    p += _ranked_problems(cat, act)
    p += _gen_block_problem(st.get("adoptionText"), act, "the adoption text")
    p += _gen_block_problem(st.get("requestText"), act, "tasks/REQUEST.md")
    readme = st.get("readmeText") or ""
    head, status = readme_parts(cat, st)
    if not readme.startswith(head) or status not in readme.split("\n"):
        p.append("activation: tasks/README.md's title and status paragraph are the generated ones for this state "
                 "(render --write regenerates them)")
    text = st.get("adoptionText") or ""
    dline, bline = ADOPTED_LINE.search(text), BATCH_LINE.search(text)
    if POLICY not in text or OWNER not in text or not dline or not bline:
        p.append("activation: the adoption text names the policy version, the owner role, its date line and its batch line")
    ranked_ids = [r.get("task") for r in act.get("ranked") or [] if isinstance(r, dict)]
    ids = opened_ids(cat, st)
    if not active:
        if act.get("adopted") is not None or act.get("opening") is not None or act.get("opened") != 0 \
                or act.get("snapshotAt") is not None or act.get("batches") != [] or act.get("holds") != {} \
                or stop.get("stopped") is not None:
            p.append("activation: before activation, adopted, opening, snapshotAt and the stop are null, opened is 0, "
                     "and there are no batches or holds")
        if dline and dline.group(1) != BLANK_DATE or bline and bline.group(1) != BLANK_BATCH:
            p.append("activation: before activation, the adoption text leaves its date and its batch blank")
    else:
        n = act.get("opened")
        if "nothing activated" in str(cat.get("status", "")):
            p.append("activation: the catalogue's status still says nothing is activated")
        if not (isinstance(act.get("adopted"), str) and DATE.match(act["adopted"])):
            p.append("activation: an activated catalogue names its (proposed) adoption date")
        if not _time(act.get("snapshotAt")):
            p.append("activation: an activated catalogue names its snapshot instant (snapshotAt, UTC)")
        if not (_int(n) and MIN_BATCH <= n <= len(ranked_ids)):
            p.append(f"activation: opened must be between {MIN_BATCH} and the length of the ranked list")
        elif dline and bline:
            if dline.group(1) != act.get("adopted"):
                p.append("activation: the adoption text's date differs from the adoption record")
            want = f"the first {n} cards of the ranked list: " + ", ".join(ranked_ids[:n]) + "."
            if bline.group(1) != want:
                p.append(f"activation: the adoption text's batch line must read: {want}")
        if act.get("opening") is not None:
            p += _opening_problems(cat, st, act, ids)
        p += _batch_history_problems(cat, st, act)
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
    # Every ranked card may have its issue recorded (the eight were created NOT OPEN before any opening). An id opens
    # nothing: a ranked card outside the opened batch keeps the not-open state and text below, whatever its mapping.
    m = mapping(st)
    # Each card's stored state is the shared availability decision at the snapshot.
    for c in cat.get("cards") or []:
        if not isinstance(c, dict):
            continue
        cid, a = c.get("id"), c.get("activity")
        if cid not in ids:
            if a != DRAFT_ACTIVITY:
                p.append(f"{cid}: " + ("in this draft catalogue every card is not open, with no issue, no report and no cross-check"
                                       if not active else "a card this activation does not open stays not open, with no issue, "
                                       "no report and no cross-check"))
            continue
        a = a if isinstance(a, dict) else {}
        rev, num = m.get(cid, (None, None))
        want = availability(cat, st, cid)[0]
        if set(a) != set(DRAFT_ACTIVITY) or a.get("activation") != want:
            p.append(f"{cid}: its stored state is {a.get('activation')!r}, but the availability decision at the snapshot "
                     f"is {want!r}")
        if not (_int(num) and a.get("issue") == num and rev == c.get("revision")):
            p.append(f"{cid}: an opened card needs its numeric issue from tasks/issues.json, at its exact revision")
        p += _listing_problems(cat, st, c, a)
    p += _operators_problems(st)
    p += assignment_problems(cat, st)
    return p


def _batch_history_problems(cat, st, act):
    """The dated publication-batch history: each manifest retained under tasks/batches/ with its digest; at most the
    budgeted weekly batches, then a latched stop; at most one cleanup batch, after the stop."""
    p, hist = [], act.get("batches")
    if not isinstance(hist, list):
        return ["activation: batches is the list of published batch manifests"]
    keys = {"week", "path", "sha256", "publishedAt", "cleanup"}
    read, last = _reader(st), None
    for i, b in enumerate(hist, 1):
        if not (isinstance(b, dict) and set(b) == keys and DATE.match(str(b["week"])) and BATCH_PATH.match(str(b["path"]))
                and HEX64.match(str(b["sha256"])) and _time(b["publishedAt"]) and isinstance(b["cleanup"], bool)):
            p.append(f"activation: batch {i} has exactly week, path (tasks/batches/<week>.json), sha256, publishedAt and cleanup")
            continue
        try:
            ok = _sha(read(b["path"])) == b["sha256"]
        except OSError:
            ok = False
        if not ok:
            p.append(f"activation: batch {i}'s manifest is not retained at {b['path']} with that digest")
        if last and b["publishedAt"] <= last:
            p.append(f"activation: batch {i} is published after the batch before it")
        last = b["publishedAt"]
        if _time(act.get("snapshotAt")) and b["publishedAt"] > act["snapshotAt"]:
            p.append(f"activation: batch {i} is published after the snapshot")
    weekly = [b for b in hist if isinstance(b, dict) and b.get("cleanup") is False]
    cleanup = [b for b in hist if isinstance(b, dict) and b.get("cleanup") is True]
    n = (act.get("budget") or {}).get("weeklyBatches")
    stopped = (act.get("stop") or {}).get("stopped")
    if _int(n) and len(weekly) > n:
        p.append(f"activation: more than {n} weekly batches")
    if _int(n) and len(weekly) >= n and not (_time(stopped) and _time(weekly[n - 1].get("publishedAt"))
                                              and stopped <= weekly[n - 1]["publishedAt"]):
        p.append("activation: the last weekly batch is published, so the stop is latched: record it no later than that batch")
    if len(cleanup) > 1 or any(not (_time(stopped) and _time(b.get("publishedAt")) and b["publishedAt"] > stopped) for b in cleanup):
        p.append("activation: at most one cleanup batch, published after the stop")
    return p


# --- the ledger ----------------------------------------------------------------------------------------------------

LEDGER_KEYS = {"id", "task", "revision", "issue", "purpose", "firstReport", "holder", "declaredOperator", "grantedAt",
               "expiresAt", "submittedAt", "submission", "disposition", "dispositionAt"}


def _end(r):
    """When a grant stops holding its account: its terminal disposition time, or never yet."""
    return r.get("dispositionAt") if r.get("disposition") in TERMINAL and _time(r.get("dispositionAt")) else None


def _overlap(a, b):
    ea, eb = _end(a), _end(b)
    return (ea is None or b["grantedAt"] < ea) and (eb is None or a["grantedAt"] < eb)


def _listed_reports(card):
    return [e for e in ((card or {}).get("activity") or {}).get("reports") or [] if isinstance(e, dict)]


def assignment_problems(cat, st):
    """The hand ledger (tasks/assignments.json): stable grant ids, chronology, lifecycle, the limits and the budget."""
    p, doc, act = [], st.get("assignments") or {}, st.get("activation") or {}
    if doc.get("schema") != ASSIGN_SCHEMA or not isinstance(doc.get("records"), list):
        return [f"assignments: schema must be {ASSIGN_SCHEMA}, with a list of records"]
    recs, ids, m = doc["records"], opened_ids(cat, st), mapping(st)
    if recs and cat.get("activated") is not True:
        p.append("assignments: no assignment exists before activation")
    by = {c.get("id"): c for c in cat.get("cards") or [] if isinstance(c, dict)}
    hours = LIMITS["reservationHours"]
    snap = act.get("snapshotAt")
    op = act.get("opening") if isinstance(act.get("opening"), dict) else {}
    stopped = (act.get("stop") or {}).get("stopped")
    good, prev_time = [], None
    rel, _ = operator_relation(st)
    for i, r in enumerate(recs, 1):
        if not (isinstance(r, dict) and set(r) == LEDGER_KEYS):
            p.append(f"assignments: record {i} has exactly {sorted(LEDGER_KEYS)}")
            continue
        tag = f"assignments: {r['id']} ({r['task']}, {r['holder']})"
        if r["id"] != f"G-{i:04d}":
            p.append(f"assignments: record {i}: grant ids are stable and sequential (G-{i:04d}); none is reused or removed")
        rev, num = m.get(r["task"], (None, None))
        if r["task"] not in ids or r["revision"] != rev or r["issue"] != num:
            p.append(f"{tag}: the task is not an opened card at this revision with this issue")
        if not (_text(r["holder"]) and _text(r["declaredOperator"])):
            p.append(f"{tag}: the holder account and the declared operator are both recorded")
        times = [r[k] for k in ("grantedAt", "expiresAt", "submittedAt", "dispositionAt") if r[k] is not None]
        if not (_time(r["grantedAt"]) and _time(r["expiresAt"]) and all(_time(x) for x in times)):
            p.append(f"{tag}: every time is a UTC time (YYYY-MM-DDTHH:MM:SSZ)")
            continue
        good.append(r)
        g, e, s, d = r["grantedAt"], r["expiresAt"], r["submittedAt"], r["dispositionAt"]
        if not 0 < (_t(e) - _t(g)).total_seconds() <= hours * 3600:
            p.append(f"{tag}: a reservation ends after its grant, up to {hours} hours later")
        if prev_time and g < prev_time:
            p.append(f"{tag}: grants are recorded in the order they were made")
        prev_time = g
        if not _time(op.get("effectiveAt")) or g < op["effectiveAt"]:
            p.append(f"{tag}: granted before the opening authority took effect")
        if _time(stopped) and g >= stopped:
            p.append(f"{tag}: granted after the stop")
        if _time(snap) and max(x for x in (g, s, d) if x is not None) > snap:
            p.append(f"{tag}: a grant, submission or disposition after the snapshot ({snap})")
        if (s is None) != (r["submission"] is None):
            p.append(f"{tag}: a submission keeps both its link and its own time")
        if r["submission"] is not None and not (COMMENT.match(str(r["submission"]))
                                                and int(COMMENT.match(str(r["submission"])).group(1)) == num):
            p.append(f"{tag}: the submission is a comment on the card's own task issue")
        if s is not None and s < g:
            p.append(f"{tag}: submitted before its grant")
        timely = s is not None and s <= e
        disp = r["disposition"]
        if disp not in HOLDING + TERMINAL:
            p.append(f"{tag}: the disposition is one of {', '.join(HOLDING + TERMINAL)}")
        if (disp in TERMINAL) != (d is not None):
            p.append(f"{tag}: a terminal disposition, and only one, records its time")
        if d is not None and (d < g or (s is not None and d < s)):
            p.append(f"{tag}: its disposition is dated before its grant or its submission")
        if disp == "reserved":
            if s is not None:
                p.append(f"{tag}: a submitted record is awaiting publication, not reserved")
            if _time(snap) and e <= snap:
                p.append(f"{tag}: its reservation ended at {e} with no submission: record it as lapsed")
        if disp in ("awaiting publication", "published") and not timely:
            p.append(f"{tag}: only a submission made within its reservation awaits publication or is published")
        if disp == "rejected" and s is None:
            p.append(f"{tag}: a rejection is of a submission, which keeps its link and time")
        if disp == "lapsed" and (timely or d < e):
            p.append(f"{tag}: a grant lapses only when its reservation ends with no timely submission")
        # Purpose: a first report, or a cross-check of an already published first report.
        if r["purpose"] not in PURPOSES:
            p.append(f"{tag}: the purpose is a first report or a cross-check")
        elif r["purpose"] == "first report":
            if r["firstReport"] is not None:
                p.append(f"{tag}: a first-report grant binds no earlier report")
            if any(x is not r and x.get("task") == r["task"] and x.get("purpose") == "first report"
                   and x.get("disposition") == "published" and _end(x) and _end(x) <= g for x in good):
                p.append(f"{tag}: this card's first report is already published; the next grant is its cross-check")
        else:
            fr = r["firstReport"] if isinstance(r["firstReport"], dict) else {}
            listed = next((x for x in _listed_reports(by.get(r["task"])) if (x.get("path"), x.get("sha256")) == (fr.get("path"), fr.get("sha256"))), None)
            fg = next((x for x in good if listed and x.get("id") == listed.get("grant")), None)
            if not listed or not fg or fg.get("disposition") != "published" or not _end(fg) or _end(fg) > g:
                p.append(f"{tag}: a cross-check grant binds the card's first report, already published before this grant")
            elif _same_control(st, fg.get("holder"), r["holder"], None):
                p.append(f"{tag}: a cross-check by the first report's author or someone sharing its control")
        for x in good:
            if x is r or not _overlap(x, r):
                continue
            if x.get("task") == r["task"]:
                p.append(f"{tag}: overlaps {x['id']} on the same card (one holder at a time)")
            if _who(x.get("holder")) == _who(r["holder"]):
                p.append(f"assignments: a second assignment for account {_who(r['holder'])} while {x['id']} still holds it")
                continue
            if (x["grantedAt"], x["id"]) > (r["grantedAt"], r["id"]):
                continue  # each overlapping pair is judged once, at the later grant
            shared = _occupancy(st, x, r["grantedAt"]) & _occupancy(st, r, r["grantedAt"])
            if shared:
                p.append(f"assignments: a second assignment for known operator {sorted(map(str, shared))[0]} while {x['id']} still holds it")
            elif _same_control(st, x["holder"], r["holder"], r["grantedAt"]):
                p.append(f"assignments: {r['id']} was granted to an account recorded, by then, as sharing control with the "
                         f"holder of live grant {x['id']} (one complete control group, however its records are split)")
            elif _end(x) is None and _end(r) is None and _time(snap) and _same_control(st, x["holder"], r["holder"], snap):
                p.append(f"assignments: an operator correction or shared control recorded after {r['id']} was granted puts it "
                         f"in one control group with live grant {x['id']}: hold both until the maintainer reconciles them")
    held = [r for r in good if r["disposition"] in HOLDING]
    reserved = sum(1 for r in held if r["disposition"] == "reserved")
    queued = len(held) - reserved
    if reserved > LIMITS["reservations"]:
        p.append(f"assignments: more than ten concurrent reservations ({reserved})")
    if queued > LIMITS["queued"]:
        p.append(f"assignments: more than twenty queued records awaiting publication ({queued})")
    if reserved + queued > LIMITS["queued"]:
        p.append(f"assignments: queue headroom: {queued} queued + {reserved} reserved exceeds the queue of twenty")
    budget = (act.get("budget") or {}).get("assignmentsPerOpenedCard")
    per_card = {}
    for r in good:
        per_card[r["task"]] = per_card.get(r["task"], 0) + 1
    for t, k in sorted(per_card.items(), key=lambda kv: str(kv[0])):
        if _int(budget) and k > budget:
            p.append(f"assignments: the budget is exhausted for task {t} ({k} grants; at most {budget} for each opened card)")
    return p


def grant_problems(new, cat, st, claims):
    """Why a proposed manual grant must be refused (empty: it may be granted). It first validates the whole current
    state and refuses on any existing problem; then checks the lane-A claims snapshot, the shared availability decision,
    the operator relation and capacity; and finally validates the whole state after the grant. `claims` is the lane-A
    claims snapshot {"readAt", "complete": true, "claimants": [accounts]}; anything else means no grant."""
    before = problems(cat, st)
    if before:
        return [f"the current state is invalid, so nothing is granted: {x}" for x in before[:5]]
    if not (isinstance(claims, dict) and claims.get("complete") is True and _time(claims.get("readAt"))
            and isinstance(claims.get("claimants"), list)
            and all(isinstance(c, str) or (isinstance(c, dict) and set(c) <= {"account", "operator"} and _text(c.get("account")))
                    for c in claims["claimants"])):
        return ["the lane-A step claims were not read completely (a dated, complete snapshot is required): no grant"]
    if phase(cat, st) != "open":
        return ["the committed snapshot does not show the batch open (prepared, or its opening authority not yet in effect "
                "at the snapshot): publish the open state first, then grant"]
    if not (isinstance(new, dict) and set(new) == LEDGER_KEYS):
        return [f"a grant has exactly {sorted(LEDGER_KEYS)}"]
    p = []
    g = new.get("grantedAt")
    if not _time(g):
        return ["a grant names its UTC time"]
    age = (_t(g) - _t(claims["readAt"])).total_seconds()
    if not 0 <= age <= CLAIMS_FRESH_SECONDS:
        p.append(f"the lane-A claims snapshot was read {claims['readAt']}, not within the hour before the grant: read again")
    if new["id"] != f"G-{len(records(st)) + 1:04d}":
        p.append(f"the grant's id is the next one, G-{len(records(st)) + 1:04d}")
    if new["disposition"] != "reserved" or any(new[k] is not None for k in ("submittedAt", "submission", "dispositionAt")):
        p.append("a new grant is a reservation, with no submission and no disposition time")
    snap = (st.get("activation") or {}).get("snapshotAt")
    if _time(snap) and g < snap:
        p.append(f"a grant is made at or after the current snapshot ({snap})")
    state, why = availability(cat, st, new["task"], g)
    if state != "available":
        p.append(f"{new['task']} is {state}: {why}" if why else f"{new['task']} is {state}")
    known = current_operators(st, new["holder"])
    mine = _who(new["declaredOperator"])
    if not _text(new["declaredOperator"]):
        p.append("hold: the request does not declare its operator")
    elif known and known != {mine}:
        p.append(f"hold: account {_who(new['holder'])} is recorded with operator {sorted(map(str, known))}, not {mine}; "
                 "resolve it in tasks/operators.json before granting")
    declared = [(new["holder"], new["declaredOperator"])] + [
        (c["account"], c["operator"]) for c in claims["claimants"] if isinstance(c, dict) and _text(c.get("operator"))]
    find = control_components(st, g, declared)
    me = find(("account", _who(new["holder"])))
    for c in claims["claimants"]:
        cw = _who(c if isinstance(c, str) else c["account"])
        ops = {_who(c["operator"])} if isinstance(c, dict) and _text(c.get("operator")) else current_operators(st, cw)
        if find(("account", cw)) == me or cw == mine or mine in ops or _who(new["holder"]) in ops \
                or any(find(("operator", o)) == me for o in ops):
            p.append(f"lane-A claim: {cw} holds a lane-A step claim and shares control with this request "
                     "(the account itself, its operator or a recorded shared control); holding both at once is not allowed")
        elif not ops:
            p.append(f"hold: the operator of lane-A claimant {cw} is not known (record it in the claims snapshot or "
                     "tasks/operators.json): no grant until it is")
    held = [r for r in records(st) if r.get("disposition") in HOLDING]
    queued = sum(1 for r in held if r.get("disposition") == "awaiting publication")
    reserved = len(held) - queued
    if queued + reserved + 1 > LIMITS["queued"]:
        p.append(f"capacity: {queued} queued records + {reserved} outstanding reserved reports + this grant exceeds "
                 "the queue of twenty")
    after_st = copy_state(st)
    after_st["assignments"]["records"] = records(st) + [new]
    after_cat, after_st = snapshot(cat, after_st, g)
    p += [f"after the grant: {x}" for x in problems(after_cat, after_st)]
    return p


# --- records: the same shape and binding checks whether a record is newly submitted or already listed ------------------

PLACEHOLDER = re.compile(r"<[^<>]{2,}>")
HEX = lambda v: isinstance(v, str) and bool(HEX64.match(v))


def _meaningful(v, words=1):
    """Text that says something: not empty, not a placeholder, not TBD, with at least `words` words."""
    return _text(v) and not PLACEHOLDER.search(v) and len(re.findall(r"\w+", v)) >= words


T = lambda v: _meaningful(v)
T3 = lambda v: _meaningful(v, 3)
INT1 = lambda v: _int(v) and v >= 1
BOOL = lambda v: isinstance(v, bool)


def LIST(item, nonempty=False):
    return ("list", item, nonempty)


def ONEOF(*xs):
    return lambda v: v in xs


def NULLOR(spec):
    return ("nullor", spec)


COMMON_SPEC = {
    "schema": lambda v: v in (REPORT_SCHEMA, XCHECK_SCHEMA),
    "task": {"id": T, "revision": INT1},
    "grant": lambda v: isinstance(v, str) and bool(GRANT_ID.match(v)),
    "policy": T, "recordRevision": INT1,
    "corrects": NULLOR({"path": T, "sha256": HEX}),
    "sources": LIST({"file": T, "sha256": HEX, "pdfPages": LIST(INT1, True)}, True),
    "inputs": LIST({"what": T, "path": T, "sha256": lambda v: HEX(v) or v == "unavailable"}),
    "author": {"account": T, "declaredOperator": T, "operatorSeparation": ONEOF("declared, unverified"), "internal": BOOL},
    "agent": {"name": T, "model": T, "instructionsFrom": T, "tools": LIST(T, True), "humanReader": T},
    "spend": {"wallMinutes": lambda v: isinstance(v, (int, float)) and not isinstance(v, bool) and v >= 0,
              "tokens": lambda v: (_int(v) and v >= 0) or v == "unavailable", "stopReached": BOOL},
    "method": T3, "scopeCompleted": T, "limits": LIST(T), "artifacts": LIST({"path": T, "sha256": HEX}), "label": T,
}
REPORT_SPEC = dict(COMMON_SPEC, **{
    "claimScope": {"cardScope": T, "claimQuote": T},
    "hypothesesUsed": LIST(T),
    "dependencies": LIST({"label": T, "pdfPage": lambda v: v is None or INT1(v), "status": ONEOF(*DEP_STATUS)}),
    "steps": LIST({"step": T, "assessment": ONEOF(*OUTCOMES), "reasons": T3}, True),
    "counterexample": {"claimed": BOOL, "description": T, "hypothesisChecks": LIST(T)},
    "outcome": ONEOF(*OUTCOMES),
    "omittedOrUnresolved": LIST(T),
})
XCHECK_SPEC = dict(COMMON_SPEC, **{
    "firstReport": {"path": T, "sha256": HEX, "recordRevision": INT1, "author": T},
    "sameScope": T,
    "conflicts": {"commonControl": T, "coAuthorship": T, "actingFor": T, "assessedAgainst": T},
    "whatWasChecked": T3, "position": ONEOF(*XPOSITIONS), "reasons": LIST(T3, True), "disputedPoints": LIST(T),
})


def _shape(spec, v, at):
    """Problems of value v against a spec: exact keys for objects, every array entry checked, typed leaves."""
    if isinstance(spec, dict):
        if not isinstance(v, dict):
            return [f"{at or 'the record'} is an object"]
        out = []
        if set(v) != set(spec):
            extra, missing = sorted(set(v) - set(spec)), sorted(set(spec) - set(v))
            out.append(f"{at or 'the record'}: " + (f"missing {missing}" if missing else "") + (f" unexpected {extra}" if extra else ""))
        for k, s in spec.items():
            if k in v:
                out += _shape(s, v[k], f"{at}.{k}" if at else k)
        return out
    if isinstance(spec, tuple) and spec[0] == "list":
        if not isinstance(v, list) or (spec[2] and not v):
            return [f"{at} is a {'non-empty ' if spec[2] else ''}list"]
        return [x for i, e in enumerate(v) for x in _shape(spec[1], e, f"{at}[{i}]")]
    if isinstance(spec, tuple) and spec[0] == "nullor":
        return [] if v is None else _shape(spec[1], v, at)
    return [] if spec(v) else [f"{at} is missing, empty or of the wrong kind"]


def record_shape_problems(rec):
    """Structure and meaningful completion of a lane-C record, shared by submission, batch and published listing."""
    if not isinstance(rec, dict):
        return ["structure: the record is not a JSON object"]
    spec = {REPORT_SCHEMA: REPORT_SPEC, XCHECK_SCHEMA: XCHECK_SPEC}.get(rec.get("schema"))
    if not spec:
        return [f"structure: the schema is {REPORT_SCHEMA} or {XCHECK_SCHEMA} (lane C, the only lane opened)"]
    p = [f"structure: {x}" for x in _shape(spec, rec, "")]
    if p:
        return p
    unresolved = rec["omittedOrUnresolved"] if spec is REPORT_SPEC else rec["disputedPoints"]
    partial = rec["spend"]["stopReached"] or (spec is REPORT_SPEC and (
        rec["outcome"] == "unable-to-assess" or any(s["assessment"] == "unable-to-assess" for s in rec["steps"])))
    if partial and not (rec["limits"] or unresolved):
        p.append("completion: a partial or unable-to-assess result lists what was left unresolved, with reasons")
    if spec is REPORT_SPEC and rec["counterexample"]["claimed"] and not rec["counterexample"]["hypothesisChecks"]:
        p.append("completion: a claimed counterexample checks each hypothesis against it")
    if spec is XCHECK_SPEC and rec["position"] == "disagree" and not rec["disputedPoints"]:
        p.append("completion: a disagreement lists the disputed points")
    return p


def _path_ok(path, cid):
    return isinstance(path, str) and _rel_record_path(path, cid) and not re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", path)


def _rel_record_path(path, cid):
    m = RECORD_PATH.match(path or "") if isinstance(path, str) else None
    return bool(m) and m.group(1) == cid and ".." not in path and "\\" not in path


def _retained(read, path, sha):
    try:
        return _sha(read(path)) == sha
    except (OSError, KeyError, TypeError):
        return False


def _load_listed(read, entry):
    """The parsed record a listing names, if its bytes are retained and match its SHA-256; else None."""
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


def first_report_of(cat, st, cid, path, sha):
    """The published first report a cross-check names, resolved from the card's own listing (never from a file the
    caller supplies): (entry, record) or (None, None)."""
    card = next((c for c in cat.get("cards") or [] if c.get("id") == cid), None)
    entry = next((e for e in _listed_reports(card) if (e.get("path"), e.get("sha256")) == (path, sha)), None)
    rec = _load_listed(_reader(st), entry) if entry else None
    return (entry, rec) if rec is not None else (None, None)


def record_problems(rec, cat, st, lifecycle="submitted"):
    """A lane-C record: structure, task and source binding, label, author and its grant, retained evidence, and for a
    cross-check the published first report. lifecycle "submitted" (its grant still holds) or "published"."""
    p = record_shape_problems(rec)
    if p:
        return p
    read = _reader(st)
    cid, rev = rec["task"]["id"], rec["task"]["revision"]
    card = next((c for c in cat.get("cards") or [] if c.get("id") == cid), None)
    if cid not in opened_ids(cat, st) or not card or rev != card.get("revision"):
        p.append("task binding: the record names an opened card at its current revision")
        return p
    if rec["policy"] != POLICY or rec["label"] != LABEL:
        p.append("label: the record carries the policy version and the standing label verbatim")
    csrc = card["source"]
    total = ((cat.get("sources") or {}).get(csrc.get("file")) or {}).get("pdfPages", 0)
    if any(s["file"] != csrc["file"] or s["sha256"] != csrc["sha256"] or not all(x <= total for x in s["pdfPages"])
           for s in rec["sources"]):
        p.append("source binding: every source read is the card's file, with the card's SHA-256 and pages inside it")
    g = next((r for r in records(st) if r.get("id") == rec["grant"]), None)
    want_purpose = "first report" if rec["schema"] == REPORT_SCHEMA else "cross-check"
    if not g:
        p.append(f"provenance: grant {rec['grant']} is not in the ledger")
    else:
        if g.get("task") != cid or g.get("revision") != rev or g.get("purpose") != want_purpose:
            p.append("provenance: the record's grant is for this card, revision and purpose")
        if _who(g.get("holder")) != _who(rec["author"]["account"]) or _who(g.get("declaredOperator")) != _who(rec["author"]["declaredOperator"]):
            p.append("provenance: the author and declared operator are those of the grant")
        allowed = ("reserved", "awaiting publication") if lifecycle == "submitted" else ("published",)
        if g.get("disposition") not in allowed:
            p.append(f"provenance: a {lifecycle} record's grant is {' or '.join(allowed)}, not {g.get('disposition')}")
        if want_purpose == "cross-check" and (g.get("firstReport") or {}) != {k: rec["firstReport"][k] for k in ("path", "sha256")}:
            p.append("provenance: the cross-check binds the first report its grant names")
    for a in rec["artifacts"]:
        if not _path_ok(a["path"], cid):
            p.append(f"evidence: an artifact lives under tasks/records/{cid}/")
        elif not _retained(read, a["path"], a["sha256"]):
            p.append(f"evidence: artifact {a['path']} is not retained with that SHA-256")
    for a in rec["inputs"]:
        if a["path"].startswith("https://"):
            continue  # an external input: its digest or 'unavailable' is declared, not retained here
        if not _path_ok(a["path"], cid):
            p.append("evidence: an input is an https URL (external) or a retained file under the card's record folder")
        elif a["sha256"] == "unavailable" or not _retained(read, a["path"], a["sha256"]):
            p.append(f"evidence: input {a['path']} is not retained with that SHA-256")
    if rec["schema"] == REPORT_SCHEMA:
        if rec["claimScope"]["claimQuote"] != (card.get("claim") or {}).get("quote"):
            p.append("task binding: claimScope.claimQuote is the card's literal claim")
    else:
        fr = rec["firstReport"]
        entry, frec = first_report_of(cat, st, cid, fr["path"], fr["sha256"])
        if not frec:
            p.append("cross-check: it binds a first report already published on this card (by its listed path and SHA-256)")
        else:
            if record_shape_problems(frec) or frec.get("task") != rec["task"] or frec.get("schema") != REPORT_SCHEMA:
                p.append("cross-check: the first report is a valid report on the same task revision")
            elif [(s["file"], s["sha256"]) for s in frec["sources"]][:1] != [(s["file"], s["sha256"]) for s in rec["sources"]][:1]:
                p.append("cross-check: the first report has the same source hashes")
            if _who((frec.get("author") or {}).get("account")) == _who(rec["author"]["account"]):
                p.append("cross-check: by the first report's own author")
            if fr["recordRevision"] != frec.get("recordRevision") or _who(fr["author"]) != _who((frec.get("author") or {}).get("account")):
                p.append("cross-check: firstReport's revision and author are the first report's")
    return p


def crosscheck_eligible(rec, first_rec):
    """Computed, never stored: a literal internal false, no recorded conflict, and an author and operator distinct
    from the first report's. Callers also require both records to be valid."""
    au, fa = (rec or {}).get("author") or {}, (first_rec or {}).get("author") or {}
    conf = (rec or {}).get("conflicts") or {}
    return (au.get("internal") is False
            and all(conf.get(k) == "none known" for k in ("commonControl", "coAuthorship", "actingFor"))
            and _who(au.get("account")) != _who(fa.get("account"))
            and _who(au.get("declaredOperator")) != _who(fa.get("declaredOperator")))


def listed(cat, st, card):
    """The records listed on a card: [(kind, entry, record or None, problems)], each validated as published."""
    out, read = [], _reader(st)
    a = (card or {}).get("activity") or {}
    for kind, key in (("report", "reports"), ("cross-check", "crossChecks")):
        for e in a.get(key) or []:
            rec = _load_listed(read, e) if isinstance(e, dict) else None
            pr = []
            if not (isinstance(e, dict) and set(e) == {"path", "sha256", "grant", "published"} and _rel_record_path(e["path"], card["id"])
                    and HEX64.match(str(e["sha256"])) and GRANT_ID.match(str(e["grant"])) and DATE.match(str(e["published"]))):
                pr.append(f"a listed {kind} has exactly path, sha256, grant and published (author, position and eligibility "
                          "are read from the record, never stored)")
            elif rec is None:
                pr.append(f"a listed {kind}'s bytes are missing, differ from its SHA-256, or are not a JSON object")
            else:
                if (rec.get("schema") == REPORT_SCHEMA) != (kind == "report"):
                    pr.append(f"a listed {kind} is a record of that kind")
                if rec.get("grant") != e["grant"]:
                    pr.append(f"a listed {kind}'s grant differs from its record's")
                pr += record_problems(rec, cat, st, lifecycle="published")
            out.append((kind, e, rec, pr))
    return out


def _listing_problems(cat, st, card, a):
    p, seen_paths, seen_grants, seen_bytes = [], set(), set(), set()
    for kind, e, rec, pr in listed(cat, st, card):
        key = e.get("path") if isinstance(e, dict) else None
        if key in seen_paths:
            p.append(f"{card['id']}: {key} is listed twice")
        seen_paths.add(key)
        sha = e.get("sha256") if isinstance(e, dict) else None
        if sha in seen_bytes:
            p.append(f"{card['id']}: the same record bytes ({str(sha)[:12]}…) are listed twice")
        seen_bytes.add(sha)
        gid = e.get("grant") if isinstance(e, dict) else None
        if gid in seen_grants:
            p.append(f"{card['id']}: grant {gid} has more than one listed record")
        seen_grants.add(gid)
        p += [f"{card['id']}: {kind} {key}: {x}" for x in pr]
    return p


def _unique_valid(cat, st, card):
    seen, out = set(), []
    for kind, e, rec, pr in listed(cat, st, card):
        if pr or e.get("path") in seen or e.get("sha256") in seen or e.get("grant") in seen:
            continue
        seen |= {e["path"], e["sha256"], e["grant"]}
        out.append((kind, e, rec))
    return out


def listed_eligible(cat, st, card, rec):
    fr = rec.get("firstReport") or {}
    _, frec = first_report_of(cat, st, card["id"], fr.get("path"), fr.get("sha256"))
    return bool(frec) and not record_problems(rec, cat, st, "published") and crosscheck_eligible(rec, frec)


def prerequisite_problems(cat, st):
    """The common state any admission to the publication path needs, checked once before the command's own checks: the
    whole catalogue, activation, ledger, operator and policy state valid (which includes a recorded opening authority
    and the policy file's exact bytes), and the batch open at the snapshot. A pending batch (records awaiting
    publication) is a valid state, so it passes. Not called from problems(): no recursion."""
    p = [f"prerequisite: {x}" for x in problems(cat, st)]
    if not p and phase(cat, st) != "open":
        p.append("prerequisite: the committed snapshot does not show the batch open (no opening authority in effect)")
    return p


def admission_problems(rec, cat, st):
    """A submitted record's admission to the publication path: the common prerequisites, then the record itself."""
    pre = prerequisite_problems(cat, st)
    return pre if pre else record_problems(rec, cat, st, "submitted")


def batch_problems(manifest, cat, st, read=None):
    """A weekly batch manifest before publication. Returns (problems, eligibility of each cross-check, computed). The
    common prerequisites come first: on an invalid state no entry is admitted and nothing is eligible."""
    st = copy_state(st)
    if read is not None:
        st["read"] = read
    pre = prerequisite_problems(cat, st)
    if pre:
        return pre, {}
    read = _reader(st)
    p, elig = [], {}
    if not isinstance(manifest, dict) or manifest.get("schema") != BATCH_SCHEMA or not isinstance(manifest.get("records"), list):
        return [f"batch: schema must be {BATCH_SCHEMA}, with a list of records"], elig
    if not (isinstance(manifest.get("week"), str) and DATE.match(manifest["week"])):
        p.append("batch: the manifest names its week (YYYY-MM-DD)")
    if stop_state(st)[0] and manifest.get("cleanup") is not True:
        p.append("batch: intake is stopped; only the one cleanup batch remains")
    entries = manifest["records"]
    cap = ((st.get("activation") or {}).get("budget") or {}).get("recordsPerBatch", LIMITS["queued"])
    if len(entries) > cap:
        p.append(f"batch: more than {cap} records in one batch")
    keys = {"path", "sha256", "submission", "authorLink", "task", "grant", "issueLabels", "disposition"}
    m, paths, grants, ledger = mapping(st), set(), set(), {r.get("id"): r for r in records(st)}
    for i, e in enumerate(entries, 1):
        if isinstance(e, dict) and "eligible" in e:
            p.append(f"batch: entry {i}: eligibility is computed, never entered in the manifest")
        if not (isinstance(e, dict) and set(e) == keys):
            p.append(f"batch: entry {i} has exactly {sorted(keys)}")
            continue
        if e["path"] in paths or e["grant"] in grants or e["sha256"] in paths:
            p.append(f"batch: entry {i}: a record (by path or bytes) or grant appears twice")
            continue
        paths |= {e["path"], e["sha256"]}
        grants.add(e["grant"])
        cid = (e["task"] or {}).get("id")
        if not _rel_record_path(e["path"], cid):
            p.append(f"batch: entry {i}: the path is tasks/records/{cid}/<name>")
            continue
        rec = _load_listed(read, e)
        if rec is None:
            p.append(f"batch: entry {i}: {e['path']} is missing, differs from its SHA-256, or is not JSON")
            continue
        if rec.get("task") != e["task"] or rec.get("grant") != e["grant"]:
            p.append(f"batch: entry {i}: the manifest's task revision and grant are the record's")
        labels = e["issueLabels"] if isinstance(e["issueLabels"], list) else []
        if TASK_LABEL not in labels or "step" in labels:
            p.append(f"batch: entry {i}: the task issue is labelled {TASK_LABEL}, never step")
        cm = COMMENT.match(str(e["submission"]))
        if not cm or int(cm.group(1)) != m.get(cid, (None, None))[1] or (ledger.get(e["grant"]) or {}).get("submission") != e["submission"]:
            p.append(f"batch: entry {i}: the submission link is the one recorded on its grant, on the card's own task issue")
        if e["authorLink"] != f"https://github.com/{((rec.get('author') or {}).get('account') or '').lstrip('@')}":
            p.append(f"batch: entry {i}: the author link is the record's author account")
        if e["disposition"] not in ("publish", "reject"):
            p.append(f"batch: entry {i}: the disposition is publish or reject")
        elif e["disposition"] == "publish":
            p += [f"batch: entry {i}: {x}" for x in record_problems(rec, cat, st, "submitted")]
            if rec.get("schema") == XCHECK_SCHEMA:
                fr = rec.get("firstReport") or {}
                _, frec = first_report_of(cat, st, cid, fr.get("path"), fr.get("sha256"))
                elig[e["path"]] = bool(frec) and not record_problems(rec, cat, st, "submitted") and crosscheck_eligible(rec, frec)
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


def facts(c, cat=None, st=None):
    """The mechanical facts the board shows for a card, and nothing else: the shared availability decision and its
    reason, and counts of the listed records that are valid and distinct. Positions and eligibility are read from the
    record bytes, never from a stored field."""
    a = c.get("activity") or {}
    if cat is None or not (a.get("reports") or a.get("crossChecks")) and a.get("activation", "not open") == "not open":
        return {"activation": a.get("activation", "not open"), "reason": "", "reportsPublished": 0, "crossChecksReceived": 0,
                "eligibleCrossChecks": 0, "reported": {k: 0 for k in POSITIONS}}
    st = st if st is not None else load_state()
    state, why = availability(cat, st, c["id"])
    valid = _unique_valid(cat, st, c)
    xs = [rec for kind, e, rec in valid if kind == "cross-check"]
    return {
        "activation": state,
        "reason": why,
        "reportsPublished": sum(1 for kind, e, rec in valid if kind == "report"),
        "crossChecksReceived": len(xs),
        "eligibleCrossChecks": sum(1 for rec in xs if listed_eligible(cat, st, c, rec)),
        "reported": {k: sum(1 for rec in xs if XPOSITION_FACT.get(rec.get("position")) == k) for k in POSITIONS},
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
    s = f["activation"]
    if s == "not open" and not active:
        s = "not open (draft; nothing activated)"
    elif f.get("reason") and s != "available":
        s += f" ({f['reason'].replace(';', ',')})"  # the semicolon separates the facts
    parts = [s, f"reports published: {f['reportsPublished']}", f"cross-checks received: {f['crossChecksReceived']}"]
    if f["crossChecksReceived"]:
        parts[-1] += f" (eligible: {f['eligibleCrossChecks']})"
        parts.append("reported: " + ", ".join(f"{k} {v}" for k, v in f["reported"].items()))
    return "; ".join(parts)


def issue_url(n):
    return f"{REPO_URL}/issues/{int(n)}"


def batch_cards(cat, st):
    """(card, issue number, state, reason) for each card in the adopted batch, in rank order."""
    by, m = {c["id"]: c for c in cat.get("cards") or []}, mapping(st)
    return [(by[cid], m[cid][1], *availability(cat, st, cid)) for cid in opened_ids(cat, st)]


def open_cards(cat, st):
    """(card, issue number) for each card that can be requested now: the shared decision says available."""
    return [(c, n) for c, n, s, _ in batch_cards(cat, st) if s == "available"]


def board_summary(cat, st):
    """One line on the board's state, shared by every page: (short, sentence)."""
    ph = phase(cat, st)
    if ph == "inactive":
        return "draft, not open", "No card is open."
    batch = batch_cards(cat, st)
    n = len(batch)
    if ph in ("prepared", "pending"):
        why = batch[0][3] if batch else "pending"
        return (f"{n} cards prepared, not open",
                f"{n} cards are prepared for a first batch, but none is open: {why}.")
    stopped, why = stop_state(st)
    if stopped:
        return "intake stopped", f"No card can be requested: {why}."
    k = len(open_cards(cat, st))
    return (f"{k} of {n} cards open by manual reservation",
            f"{k} of the {n} cards in the first batch can be requested now, each by a manual reservation; every other card is not offered.")


def _open_section(cat, st):
    act, batch = st["activation"], batch_cards(cat, st)
    ph = phase(cat, st)
    items = "".join(
        f'<li><a href="#{_e(c["id"])}">{_e(c["id"])} r{_e(c["revision"])}</a> ({_e(c["source"]["volume"])}): {_e(c["title"])}; '
        f'stop {_e(c["stop"]["minutes"])} min; task issue <a href="{_e(issue_url(n))}">#{_e(n)}</a>; '
        f'<b>{_e(s)}</b>{": " + _e(why) if why and s != "available" else ""}</li>' for c, n, s, why in batch)
    head = {"prepared": "Prepared, not open", "pending": "Prepared, not yet open"}.get(ph) or (
        "Intake stopped" if stop_state(st)[0] else "Open by manual reservation")
    return [
        '  <section id="open-now" class="note">',
        f'    <h2>{head} ({_e(board_summary(cat, st)[0])}; as of {_e(act.get("snapshotAt"))})</h2>',
        f"    <ol>{items}</ol>",
        '    <p id="task-request">How to ask: comment on the card\'s own task issue using '
        f'<a href="{_e(REQUEST_URL)}">the request template</a>, only while the card above is shown as available. '
        f'{_e(OWNER.capitalize())} grants each reservation by hand and records it in tasks/assignments.json; it lasts up to '
        f'{LIMITS["reservationHours"]} hours unless a record is submitted, and a submitted record holds the account and its '
        "known operator until it is published or a terminal disposition is recorded. One assignment at a time for each "
        "account and each known operator; not while holding a lane-A step claim. These are manual checks of a snapshot: "
        "the claims bot does not stop a task holder from claiming a step later. Task issues carry the label "
        '<span class="mono">research-task</span>; the claims bot ignores them and <span class="mono">/claim</span> does not apply.</p>',
        "  </section>",
    ]


def _title_note(cat, st):
    ph = phase(cat, st)
    if ph == "inactive":
        return " (draft)"
    if ph in ("prepared", "pending"):
        return " (prepared; not open)"
    return " (intake stopped)" if stop_state(st)[0] else ""


def render(cat, state=None):
    st = state if state is not None else load_state()
    active = cat.get("activated") is True
    ph = phase(cat, st)
    n = counts(cat)
    total = len(cat.get("cards") or [])
    issue_of = {c["id"]: num for c, num, _, _ in batch_cards(cat, st)} if ph == "open" else {}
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
                f = facts(c, cat, st)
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
        f"<title>Research-task board{_title_note(cat, st)} · qpcp-proofs</title>",
        '<link rel="stylesheet" href="assets/site.css">',
        "</head>",
        "<body>",
        '<header id="site-header"></header>',
        '<main class="wrap">',
        f"  <h1>Research-task board{_title_note(cat, st)}</h1>",
        f'  <p class="small sans" id="task-totals">Catalogue version {_e(cat["catalogueVersion"])}, policy <span class="mono">{_e(cat["policy"])}</span> ' + (
            (f'(adopted {_e(st["activation"]["adopted"])}: <a href="{_e(st["activation"]["opening"]["url"])}">the opening authority</a>, '
             f'in effect from {_e(st["activation"]["opening"]["effectiveAt"])}). '
             if ph in ("open", "pending") else f'(adoption proposed for {_e(st["activation"]["adopted"])}; not in force: no opening authority is recorded). ')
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
        (f"      <li id=\"task-availability\">{_e(board_summary(cat, st)[1])} "
         + ("Can be requested now: " + ", ".join(_e(c["id"]) for c, _ in open_cards(cat, st)) + ". " if open_cards(cat, st) else "")
         + 'Every other card on this page is not offered. <a href="#open-now">Each batch card\'s state and reason</a>. '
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
    """The agents page's board entry, from the shared availability decision. Before activation: unchanged."""
    if cat.get("activated") is not True:
        return INACTIVE_ENTRY
    short, sentence = board_summary(cat, st)
    cards = "; ".join(f'<a href="tasks.html#{_e(c["id"])}">{_e(c["id"])}</a> (task issue #{_e(num)}): {_e(s)}'
                      + (f" ({_e(why)})" if why and s != "available" else "") for c, num, s, why in batch_cards(cat, st))
    ask = ('To ask for an available card, see <a href="tasks.html#task-request">how to ask</a>: a comment on the card\'s own '
           "task issue, granted by hand by the maintainer. " if open_cards(cat, st) else "No card can be requested now. ")
    return (
        f'    <li id="not-open-board"><b>The research-task board.</b> {_e(sentence)} The first batch: {cards}. {ask}'
        '<span class="mono">/claim</span> does not apply and the claims bot ignores task issues. Its page, '
        f'<a href="tasks.html" id="task-board-link">the research-task board ({_e(short)})</a>, shows every card.</li>\n')


AGENTS_HEAD = re.compile(r'  <h2 id="not-open">[^<]*</h2>\n')
INACTIVE_HEAD = '  <h2 id="not-open">Not open yet</h2>\n'


def agents_head(cat, st):
    """The heading over the board entry: it may say "not open" only when nothing can be requested."""
    return INACTIVE_HEAD if not open_cards(cat, st) else '  <h2 id="not-open">Not open yet, or open only in part</h2>\n'


RESEARCH_PAGE = ROOT / "docs" / "research.html"
RESEARCH_ENTRY = re.compile(r'  <p class="small sans" id="task-board-link">.*?</p>\n', re.S)
INACTIVE_RESEARCH = (
    '  <p class="small sans" id="task-board-link">Separately: the <a href="tasks.html">research-task board (draft, not open)</a>\n'
    "    lists archive claims and questions catalogued as possible future tasks. It is an inactive draft: no task is open,\n"
    "    and it is outside every count.</p>\n")


def research_entry(cat, st):
    """The research page's paragraph about the board, from the shared decision. Before activation: unchanged."""
    if cat.get("activated") is not True:
        return INACTIVE_RESEARCH
    short, sentence = board_summary(cat, st)
    return (
        f'  <p class="small sans" id="task-board-link">Separately: the <a href="tasks.html">research-task board ({_e(short)})</a>\n'
        f"    lists archive claims and questions catalogued as possible future tasks. {_e(sentence)}\n"
        "    The board is outside every count.</p>\n")


def render_research(cat, st, page):
    """docs/research.html with its board paragraph replaced (the only part of that page this script writes)."""
    if len(RESEARCH_ENTRY.findall(page)) != 1:
        raise ValueError("docs/research.html must hold exactly one task-board-link paragraph")
    return RESEARCH_ENTRY.sub(lambda _: research_entry(cat, st), page, count=1)


def render_agents(cat, st, page):
    """docs/agents.html with its board entry and the heading above it replaced (the only parts this script writes)."""
    if len(AGENTS_ENTRY.findall(page)) != 1 or len(AGENTS_HEAD.findall(page)) != 1:
        raise ValueError("docs/agents.html must hold exactly one not-open heading and one not-open-board entry")
    page = AGENTS_HEAD.sub(lambda _: agents_head(cat, st), page, count=1)
    return AGENTS_ENTRY.sub(lambda _: agents_entry(cat, st), page, count=1)


README_HEAD = re.compile(r"\A# Research tasks \([^\n]*\)\n")
README_STATUS = re.compile(r"^\*\*Status of the cards\.\*\* [^\n]*$", re.M)
INACTIVE_README_HEAD = "# Research tasks (draft package; nothing activated)\n"
INACTIVE_README_STATUS = (
    "**Status of the cards.** No card is open. No task issue exists, and `/claim` does not apply to these cards. "
    "A reviewed change that completes `activation.json`, `issues.json` and the adoption text only prepares a batch; a card "
    "can be requested only once the maintainer's dated opening authority is recorded in `activation.json` and in effect. "
    "`scripts/task_board.py check` refuses any other way of opening a card, including flipping `activated` alone.")


def readme_parts(cat, st):
    """The README's title and its status paragraph, generated from the shared decision."""
    if cat.get("activated") is not True:
        return INACTIVE_README_HEAD, INACTIVE_README_STATUS
    short, sentence = board_summary(cat, st)
    return (f"# Research tasks ({short})\n",
            f"**Status of the cards.** {sentence} Each card's state and its reason are on the board page; "
            "`/claim` does not apply to these cards. `scripts/task_board.py check` refuses any state the shared "
            "availability decision does not give.")


def render_readme(cat, st, text):
    if not README_HEAD.match(text) or len(README_STATUS.findall(text)) != 1:
        raise ValueError("tasks/README.md must open with its generated title and hold one status paragraph")
    head, status = readme_parts(cat, st)
    text = README_HEAD.sub(lambda _: head, text, count=1)
    return README_STATUS.sub(lambda _: status, text, count=1)


SITE = "https://qpcpconjecture.github.io/qpcp-proofs/"


def issue_title(c):
    return f"Research task {c['id']} r{c['revision']}: {c['title']}"


NOT_OPEN_HEAD = "**NOT OPEN: pending activation.**"


def issue_head(c, cat, st):
    """The issue text's heading, from the shared decision: open, or not open with its reason."""
    rev = c["revision"]
    state, why = availability(cat, st, c["id"])
    if state == "not open":
        return (f"{NOT_OPEN_HEAD} This issue is not open for work. It opens only when the maintainer's dated "
                f"opening authority is recorded and in effect and `tasks/issues.json` on main maps this issue to {c['id']} "
                f"revision {rev}. Until then, do not ask for a reservation here and do not start work.")
    if state == "available":
        return (f"**Open by manual reservation** under the opening authority of {st['activation']['adopted']}: "
                f"`tasks/issues.json` on main maps this issue to {c['id']} revision {rev}. Ask before starting work.")
    return (f"**NOT OPEN NOW: {state}.** {why[:1].upper() + why[1:]}. Do not ask for a reservation here and do not "
            "start work; the board page shows the card's current state.")


def issue_text(c, cat, st=None):
    """The task issue's text. Before activation (or for a card not opened) it is headed NOT open pending activation;
    the maintainer creates the issue with that text, and replaces the heading with the opened one at activation."""
    st = st if st is not None else load_state()
    src, rev = c["source"], c["revision"]
    head = issue_head(c, cat, st)
    return "\n".join([
        f"# {issue_title(c)}",
        "",
        head,
        "",
        f"- **Full card:** {SITE}tasks.html#{c['id']} (data: {CATALOGUE_URL}, card {c['id']}, revision {rev}).",
        f"- **Source:** `{src['file']}` ({src['volume']}), {src['locator']}; {_pages(src)}.",
        f"- **Source SHA-256:** `{src['sha256']}`",
        f"- **Policy:** `{POLICY}`, {REPO_URL}/blob/main/tasks/policy/qpcp-tasks-1-archival.md, "
        f"adopted by {REPO_URL}/blob/main/tasks/policy/qpcp-tasks-1-adoption.md (in force only once its dated opening authority is recorded and in effect).",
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
        cat, st = load(), load_state()
        if args[-1] == "--write":
            # The generated texts come first: they are part of the state the check reads.
            act = st["activation"]
            for f in (ADOPTION_FILE, REQUEST_FILE):
                f.write_text(with_operating_text(f.read_text(encoding="utf-8"), act), encoding="utf-8")
            README_FILE.write_text(render_readme(cat, st, README_FILE.read_text(encoding="utf-8")), encoding="utf-8")
            st = load_state()
        p = problems(cat, st)
        if p:
            print(f"refusing to render: {len(p)} problem(s); run `check`", file=sys.stderr)
            return 1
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
        # check-grant <proposed ledger row.json> <lane-A claims snapshot.json>
        p = grant_problems(_read_json_arg(args[1]), load(), load_state(), _read_json_arg(args[2]))
    elif len(args) == 2 and args[0] == "check-record":
        # check-record <record.json>: a cross-check's first report is resolved from the card's own listing
        p = admission_problems(_read_json_arg(args[1]), load(), load_state())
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
