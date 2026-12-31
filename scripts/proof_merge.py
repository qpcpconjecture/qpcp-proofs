#!/usr/bin/env python3
"""The interim proof merger: merges one proof pull request whose check passed. OFF unless the repository
variable PROOF_MERGE is exactly "on". MAINTAINERS.md, "Automatic merging of proofs (interim)", is the
maintainer's decision of 2026-12-27 and the limits it accepts. This is not the writer of
automerge/DESIGN.md, which stays disabled and untouched.

    proof_merge.py plan    READ-ONLY: what one run would do, and why, as JSON. It never writes.
    proof_merge.py merge   the same decision; if every rule holds, ONE merge, then dispatch verify-main,
                           status, and triage (event "merged", for this pull request). Exit 1 only if a
                           merge or a dispatch failed (loudly).

Run by .github/workflows/proof-merge.yml from main, with python3 -I. It never checks out, builds, imports
or runs anything from a pull request: it reads pull requests through the API only.

Inputs (environment): GITHUB_REPOSITORY, GH_TOKEN, PROOF_MERGE, PROOF_MERGE_CAP, EVENT_NAME
(workflow_run, workflow_dispatch or schedule), RUN_ID and RUN_HEAD_SHA (workflow_run: the completed `check`
run), INPUT_PR (workflow_dispatch: a pull request number).

On `schedule` (the hourly backstop, for instance for proofs the cap held back; it decides the oldest open
proof pull requests whatever held them): if the cap is reached, or rule h below does not hold, nothing more is
read. Otherwise the open pull requests into main that are not
drafts and list exactly one added file QPCP/Proofs/S<N>.lean are taken oldest first (lowest number), at
most SWEEP_MAX of them, and each is decided exactly as a manual dispatch for that number would be (the
same evaluate, every rule below). The first that passes is merged, and the run stops: at most one merge
per run.

It merges a pull request only if ALL of these hold, each read fresh from the API in this run:
  a. it is open, not a draft, targets main, and is the only open pull request whose head is the commit
     the `check` run tested;
  b. it changes exactly one file, status "added", path QPCP/Proofs/S<N>.lean (not a reserved test id),
     a regular file (Git mode 100644) at the head, and nothing else;
  c. the step has a statement on main, is in steps.json and step-issues.json on main, is not proved,
     refuted or retired on main, and its issue is open and not labelled disputed or retired; no other open
     pull request adds QPCP/Refutations/<the same step>.lean;
  d. `check` (.github/workflows/check.yml, event pull_request) concluded success on exactly that head;
     its `pull request` and `check` jobs succeeded in the run's own attempt; the run is the one that
     started this workflow (on dispatch: the newest run for that head), and no newer run exists for it;
     every pull request the run names has main of this repository as its base;
  e. no review requests changes; no label disputed or needs-maintainer; the step's issue is assigned to
     nobody but the author (the claims bot keeps the assignee equal to the claim holder);
  f. automerge_model.decide(snapshot, allow_maintainer=True) says eligible, or waits only for the inputs
     this merger accepts it does not have (WAIVED below); every refuse or manual reason blocks;
  g. fewer than PROOF_MERGE_CAP (default 1, at most 30) pull requests were merged by
     github-actions[bot] in the last 24 hours; a merge in that window whose merger is missing or not a
     recognisable login stops it (fail closed);
  h. main is not red: among the newest 100 runs of verify-main on main (one request), the newest that
     reached a verdict concluded success. A run not yet completed, a skipped run, and a cancelled run that a
     newer run superseded (a newer run on main cancels a waiting one: the next run by id was created within
     SUPERSEDED_SECONDS of the cancellation) have no verdict and are passed over. Every other conclusion
     (failure, timed_out, startup_failure, ...) is a verdict and refuses: a red verification means the last
     merge is to be reverted, or the failure explained, first. A cancelled run that was not superseded (a job
     that hit its timeout, which GitHub reports as cancelled, or a run cancelled by hand) refuses too, until a
     new verify-main on main succeeds. No verdict on that page, a run newer than the
     verdict that is a re-run without a verdict (attempt 2 or later, unfinished, cancelled or skipped: it
     hides its earlier verdict), or a listing of another shape: refused (fail closed).
     "In progress" is deliberately not a refusal: the rule is about the newest verdict, not about main's
     current head, or merges would wait for one verification each. The consequence: after a bad merge,
     further merges (up to the cap) can land until the verification that covers it concludes red; once it
     has, nothing more merges;
  i. the check run of rule d was created at most CHECK_MAX_AGE_DAYS before this run. Its creation, not its
     completion: the event that created it fixed the merge commit it tested, and a re-run tests that same
     commit again. Without this, the hourly path could merge on a check made against a much older main.
     To refresh: the contributor pushes a commit, or a maintainer closes and reopens the pull request.
Then: PUT pulls/<n>/merge with merge_method "merge" and sha = the head, once. Anything unexpected,
missing or ambiguous: nothing is done, and the reason is printed. It never retries a merge, and never
closes, labels or comments, or touches any other pull request. Closing the step's issue (which, on the
first live run, #563, a merge with this token did not do through "Closes #N", for a cause not established)
and duplicate proofs is triage.yml's work, which already may write issues; this script only dispatches it.
"""

import base64
import datetime
import importlib.util
import json
import os
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


model = _load("qpcp_automerge_model", "scripts/automerge_model.py")
maintainers = _load("qpcp_maintainers", "scripts/maintainers.py")
log_safe = _load("qpcp_logsafe", "scripts/logsafe.py").log_safe
loads_strict = model.loads_strict

TARGET = "main"
CHECK_WORKFLOW = ".github/workflows/check.yml"
REQUIRED_JOBS = ("pull request", "check")
PROOF = re.compile(r"^QPCP/Proofs/(S\d{3,6})\.lean$")
RESERVED = re.compile(r"^S9\d{5}$")
SHA = re.compile(r"^[0-9a-f]{40}$")
HOLD_LABELS = ("disputed", "needs-maintainer")
BOT = "github-actions[bot]"
LOGIN = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})(?:\[bot\])?$")   # an account or app login
DEFAULT_CAP, MAX_CAP = 1, 30
DISPATCH = ("verify-main.yml", "status.yml", "triage.yml")   # triage with {"pr": <n>, "event": "merged"}
MAX_PAGES = 30
SWEEP_MAX = 5   # on schedule: at most this many candidate proofs are decided in one run
VERIFY_WORKFLOW = ".github/workflows/verify-main.yml"
NO_VERDICT = ("skipped",)               # rule h: a conclusion that says nothing about main
# Rule h: a cancelled verify-main run says nothing about main only if a newer run superseded it, that is,
# the run next to it by id was created within this many seconds of its cancellation (its updated_at). On
# 2026-12-31 every one of the 103 cancelled runs on main had such a successor, 1 or 2 seconds apart.
# A run cancelled any other way (a timeout, which GitHub reports as cancelled, or by hand) is a verdict.
SUPERSEDED_SECONDS = 10
CHECK_MAX_AGE_DAYS = 7                  # rule i: the most a `check` may be older than this run
# The model's waits this merger accepts, exactly (MAINTAINERS.md, accepted limits): it has no lifecycle
# generation, no claims replay (rule e reads the claim holder from the step issue's assignee instead) and no
# trusted evidence record (rule d reads the run and its jobs instead). Any other reason blocks.
WAIVED = frozenset({
    "the pull request's lifecycle generation is unknown (no opened/reopened event was captured)",
    "the claims replay is not known to be complete at its watermark",
    "no evidence record for this pull request",
})
CLOSING_QUERY = ("query($owner: String!, $name: String!, $number: Int!) { repository(owner: $owner, name: $name) "
                 "{ pullRequest(number: $number) { closingIssuesReferences(first: 100) { totalCount "
                 "nodes { number repository { databaseId } } } } } }")


class NotFound(Exception):
    pass


class ApiError(Exception):
    """A read or write whose outcome is not a clear answer (network, 5xx, bad JSON)."""


class Refused(Exception):
    """GitHub answered a write with a definite refusal (4xx)."""


class No(Exception):
    """A rule does not hold: do nothing, and say why."""


def need(ok, why):
    if not ok:
        raise No(why)


# ---------------------------------------------------------------- the API

class Api:
    """GETs; the one fixed GraphQL read; and exactly two writes: merge and dispatch."""

    def __init__(self, repo, token):
        self.repo, self.token = repo, token
        self.owner, self.name = repo.split("/", 1)

    def _call(self, method, url, body=None):
        req = urllib.request.Request(
            "https://api.github.com" + url, method=method,
            data=json.dumps(body).encode() if body is not None else None,
            headers={"Accept": "application/vnd.github+json", "Authorization": f"Bearer {self.token}",
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "qpcp-proof-merge"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                raw = r.read()
                return r.status, (loads_strict(raw) if raw else None)
        except urllib.error.HTTPError as e:
            if e.code == 404 and method == "GET":
                raise NotFound(url)
            if 400 <= e.code < 500 and e.code != 429:
                raise Refused(f"{method} {url}: HTTP {e.code}")
            raise ApiError(f"{method} {url}: HTTP {e.code}")
        except (urllib.error.URLError, TimeoutError, OSError, ValueError) as e:
            raise ApiError(f"{method} {url}: {e.__class__.__name__}")

    def get(self, path):
        try:
            return self._call("GET", f"/repos/{self.repo}{path}")[1]
        except Refused as e:
            raise ApiError(str(e))

    def closing_issues(self, number):
        body = {"query": CLOSING_QUERY, "variables": {"owner": self.owner, "name": self.name, "number": number}}
        try:
            return self._call("POST", "/graphql", body)[1]
        except Refused as e:
            raise ApiError(str(e))

    def merge(self, number, sha):
        return self._call("PUT", f"/repos/{self.repo}/pulls/{number}/merge", {"merge_method": "merge", "sha": sha})[1]

    def dispatch(self, workflow, inputs=None):
        body = {"ref": TARGET} if inputs is None else {"ref": TARGET, "inputs": inputs}
        status, _ = self._call("POST", f"/repos/{self.repo}/actions/workflows/{workflow}/dispatches", body)
        return status


def pages(api, path, key=None):
    """Every item of a paginated listing, or No if it does not end within MAX_PAGES."""
    out = []
    sep = "&" if "?" in path else "?"
    for page in range(1, MAX_PAGES + 1):
        got = api.get(f"{path}{sep}per_page=100&page={page}")
        items = got.get(key) if key else got
        need(type(items) is list, f"the listing {path} is not a list")
        out += items
        if len(items) < 100:
            return out
    raise No(f"the listing {path} did not end within {MAX_PAGES} pages")


def file_at(api, path, ref):
    """(bytes, blob sha) of a file at a commit, or None if absent."""
    try:
        c = api.get(f"/contents/{path}?ref={ref}")
    except NotFound:
        return None
    need(type(c) is dict and c.get("type") == "file" and c.get("encoding") == "base64",
         f"{path} at {ref[:7]} is not a regular file in the API's answer")
    return base64.b64decode(c["content"]), c["sha"]


def must_file(api, path, ref):
    got = file_at(api, path, ref)
    need(got is not None, f"{path} is missing on main")
    return got


def tree_entry(api, commit, path):
    """The Git tree entry (mode, type, sha) of `path` at `commit`, or None."""
    c = api.get(f"/git/commits/{commit}")
    sha = c["tree"]["sha"]
    parts = path.split("/")
    for i, part in enumerate(parts):
        t = api.get(f"/git/trees/{sha}")
        need(t.get("truncated") is False, "a Git tree listing is truncated")
        hit = [e for e in t["tree"] if e.get("path") == part]
        if len(hit) != 1:
            return None
        if i == len(parts) - 1:
            return hit[0]["mode"], hit[0]["type"], hit[0]["sha"]
        need(hit[0]["type"] == "tree", f"{'/'.join(parts[:i + 1])} is not a folder")
        sha = hit[0]["sha"]


def instant(x):
    return model.instant(x)


# ---------------------------------------------------------------- the decision

def parse_cap(value):
    if value is None or value == "":
        return DEFAULT_CAP
    need(type(value) is str and re.fullmatch(r"[1-9][0-9]?", value) is not None and int(value) <= MAX_CAP,
         f"PROOF_MERGE_CAP is not a whole number from 1 to {MAX_CAP}")
    return int(value)


def find_run(api, env, repo_id):
    """(run, head): the completed `check` run this decision rests on (rule d, first part)."""
    wf = api.get(f"/actions/workflows/{CHECK_WORKFLOW.rsplit('/', 1)[1]}")
    need(wf.get("path") == CHECK_WORKFLOW and type(wf.get("id")) is int, "the check workflow could not be identified")
    if env.get("EVENT_NAME") == "workflow_run":
        rid = env.get("RUN_ID", "")
        need(re.fullmatch(r"[1-9][0-9]{0,15}", rid) is not None, "the triggering run id is malformed")
        run = api.get(f"/actions/runs/{rid}")
        need(run.get("head_sha") == env.get("RUN_HEAD_SHA"), "the triggering run's head is not the event's")
        head = run.get("head_sha")
    elif env.get("EVENT_NAME") == "workflow_dispatch":
        n = env.get("INPUT_PR", "")
        need(re.fullmatch(r"[1-9][0-9]{0,9}", n) is not None, "the pull request number is malformed")
        head = api.get(f"/pulls/{n}").get("head", {}).get("sha")
        need(type(head) is str and SHA.fullmatch(head) is not None, "the pull request's head could not be read")
        runs = pages(api, f"/actions/workflows/{wf['id']}/runs?event=pull_request&head_sha={head}", "workflow_runs")
        done = [r for r in runs if r.get("status") == "completed" and r.get("head_sha") == head]
        need(done, "no completed check run for this head")
        run = max(done, key=lambda r: r["id"])
    else:
        raise No("not started by a completed check run or a manual dispatch")
    need(type(head) is str and SHA.fullmatch(head) is not None, "the tested head is not a commit id")
    need(run.get("workflow_id") == wf["id"] and run.get("path") == CHECK_WORKFLOW, "the run is not of check.yml")
    need(run.get("event") == "pull_request", "the run is not a pull_request run")
    need(run.get("status") == "completed" and run.get("conclusion") == "success", "check did not conclude success")
    need((run.get("repository") or {}).get("id") == repo_id, "the run is not in this repository")
    # The run's own pull request list (empty for a fork's pull request): every base it names must be main
    # of this repository.
    named = run.get("pull_requests")
    need(type(named) is list, "the run's pull request list is missing")
    for p in named:
        base = (p or {}).get("base") or {}
        need(base.get("ref") == TARGET and (base.get("repo") or {}).get("id") == repo_id,
             f"rule d: the check run names a base other than main ({str(base.get('ref'))[:100]!r})")
    attempt = run.get("run_attempt")
    need(type(attempt) is int and attempt >= 1, "the run has no attempt number")
    # Newest: no other check run, in any state, exists for this head after this one.
    runs = pages(api, f"/actions/workflows/{wf['id']}/runs?event=pull_request&head_sha={head}", "workflow_runs")
    need(all(r.get("id", 0) <= run["id"] for r in runs if r.get("head_sha") == head),
         "a newer check run exists for this head")
    need(all(r.get("run_attempt", 1) <= attempt for r in runs if r.get("id") == run["id"]),
         "the run has a newer attempt")
    jobs = pages(api, f"/actions/runs/{run['id']}/attempts/{attempt}/jobs", "jobs")
    for name in REQUIRED_JOBS:
        hit = [j for j in jobs if j.get("name") == name]
        need(len(hit) == 1 and hit[0].get("conclusion") == "success" and hit[0].get("run_attempt") == attempt,
             f"the job {name!r} did not succeed in attempt {attempt}")
    return run, head


def main_verdict(api):
    """Rule h: the newest verification of main that reached a verdict, as (run id, conclusion). One request
    (one page of the newest 100 verify-main runs on main). Runs not completed, skipped runs, and cancelled
    runs that a newer run superseded (SUPERSEDED_SECONDS) carry no verdict and are passed over; any other
    conclusion is a verdict. Raises No when a cancelled run was not superseded (it timed out, or was
    cancelled by hand; the newest run in the listing has no successor), when the page holds no verdict, when
    a run passed over is a re-run (attempt 2 or later: its earlier verdict, possibly red, is no longer
    visible), or when the listing is not what it should be (fail closed)."""
    got = api.get(f"/actions/workflows/{VERIFY_WORKFLOW.rsplit('/', 1)[1]}/runs?branch={TARGET}"
                  "&exclude_pull_requests=true&per_page=100&page=1")
    runs = got.get("workflow_runs")
    need(type(runs) is list, "rule h: the verifications of main could not be listed")
    for r in runs:
        need(type(r) is dict and type(r.get("id")) is int and r.get("path") == VERIFY_WORKFLOW
             and r.get("head_branch") == TARGET,
             "rule h: the listing of verifications of main holds a run that is not verify-main on main")
    runs = sorted(runs, key=lambda r: r["id"])
    for i in range(len(runs) - 1, -1, -1):
        r = runs[i]
        passed_over = r.get("status") != "completed" or r.get("conclusion") in NO_VERDICT
        if passed_over or r.get("conclusion") == "cancelled":
            need(r.get("run_attempt") == 1,
                 f"rule h: verify-main run {r['id']} on main is a re-run without a verdict, so its earlier verdict "
                 "is not known here")
        if passed_over:
            continue
        if r.get("conclusion") == "cancelled":
            cancelled = instant(r.get("updated_at"))
            nxt = instant(runs[i + 1].get("created_at")) if i + 1 < len(runs) else None
            need(cancelled is not None and nxt is not None
                 and abs((nxt - cancelled).total_seconds()) <= SUPERSEDED_SECONDS,
                 f"rule h: verify-main run {r['id']} on main was cancelled without being superseded by a newer run "
                 "(for example it timed out, or was cancelled by hand), so main has no verdict: start verify-main "
                 "on main by hand (Actions, verify-main, Run workflow); a green run lets merging resume")
            continue
        return r["id"], r.get("conclusion")
    raise No("rule h: no verification of main with a verdict was found among the newest 100 verify-main runs")


def need_main_green(api):
    """Rule h: refuse unless the newest verdict on main is success. Returns that run's id."""
    rid, conclusion = main_verdict(api)
    need(conclusion == "success",
         f"rule h: main's newest verification, verify-main run {rid}, concluded {str(conclusion)[:40]}, not success: "
         "a red verification means the last merge is to be reverted, or the failure explained, first "
         "(then a green verify-main on main lets merging resume)")
    return rid


def effective_reviews(reviews):
    last = {}
    for r in sorted(reviews, key=lambda r: (r.get("submitted_at") or "", r.get("id") or 0)):
        if r.get("state") in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            last[(r.get("user") or {}).get("login") or ""] = r["state"]
    return [{"user": u, "state": s} for u, s in sorted(last.items())]


def merged_by_workflow(api, now):
    """Rule g: how many pull requests github-actions[bot] merged in the 24 hours before now. Raises No when
    the listing does not end, or a merger in the window is missing or not a recognisable login."""
    since = instant(now) - datetime.timedelta(hours=24)
    recent = 0
    for page in range(1, MAX_PAGES + 1):
        got = api.get(f"/pulls?state=closed&sort=updated&direction=desc&per_page=100&page={page}")
        need(type(got) is list, "the closed pull requests could not be listed")
        for p in got:
            when = instant(p.get("merged_at"))
            if when is not None and when >= since:
                by = api.get(f"/pulls/{p['number']}").get("merged_by")
                login = by.get("login") if type(by) is dict else None
                need(type(login) is str and LOGIN.fullmatch(login) is not None,
                     f"rule g: #{p['number']} merged in the window, but who merged it is missing or not recognised")
                recent += login == BOT
        last = instant(got[-1].get("updated_at")) if got else None
        if len(got) < 100 or (last is not None and last < since):
            return recent
    raise No("the merges of the last 24 hours could not be listed completely")


def evaluate(api, env, now):
    """{"merge": bool, "pr", "head", "reasons", "facts"}. Reads only."""
    out = {"merge": False, "pr": None, "head": None, "reasons": [], "facts": {}}
    try:
        need(env.get("PROOF_MERGE") == "on", "the switch is off (repository variable PROOF_MERGE is not \"on\")")
        cap = parse_cap(env.get("PROOF_MERGE_CAP"))
        repo = api.get("")
        need(repo.get("full_name", "").lower() == env.get("GITHUB_REPOSITORY", "").lower() and type(repo.get("id")) is int,
             "the repository could not be identified")
        need(repo.get("default_branch") == TARGET, "the default branch is not main")
        rid = repo["id"]
        M = api.get(f"/branches/{TARGET}").get("commit", {}).get("sha")
        need(type(M) is str and SHA.fullmatch(M) is not None, "main's tip could not be read")

        # d. the check run
        run, H = find_run(api, env, rid)
        out["head"], out["facts"]["run"] = H, {"id": run["id"], "attempt": run["run_attempt"]}

        # a. the one open pull request at that head, read fresh
        opened = pages(api, "/pulls?state=open")
        at = [p for p in opened if (p.get("head") or {}).get("sha") == H]
        need(len(at) == 1, f"{len(at)} open pull requests have the tested head (exactly one is required)")
        n = at[0]["number"]
        out["pr"] = n
        if env.get("EVENT_NAME") == "workflow_dispatch":
            need(str(n) == env.get("INPUT_PR"), "rule a: the requested pull request is not the one at the tested head")
        pr = api.get(f"/pulls/{n}")
        need(pr.get("state") == "open" and pr.get("merged") is False and pr.get("draft") is False,
             "the pull request is not open, or is a draft")
        need((pr.get("base") or {}).get("ref") == TARGET and ((pr.get("base") or {}).get("repo") or {}).get("id") == rid,
             "the pull request does not target main of this repository")
        need((pr.get("head") or {}).get("sha") == H, "the pull request's head moved after the check")
        author_id = (pr.get("user") or {}).get("id")
        need(type(author_id) is int and author_id > 0, "the author has no numeric id")

        # b. exactly one added proof file, a regular file
        files = pages(api, f"/pulls/{n}/files")
        need(pr.get("changed_files") == 1 and len(files) == 1, f"rule b: it changes {pr.get('changed_files')} files ({len(files)} listed), not 1")
        f = files[0]
        need(f.get("status") == "added", f"rule b: the file is {f.get('status')}, not added")
        need("previous_filename" not in f, "the file is a rename")
        path = f.get("filename")
        m = PROOF.fullmatch(path) if type(path) is str else None
        need(m is not None, "the file is not QPCP/Proofs/S<N>.lean")
        sid = m.group(1)
        need(not RESERVED.fullmatch(sid), f"{sid} is reserved for the test suite")
        entry = tree_entry(api, H, path)
        need(entry is not None and entry[0] == "100644" and entry[1] == "blob" and entry[2] == f.get("sha"),
             "the proof is not a regular file (Git mode 100644) with the listed blob at the head")
        out["facts"].update(step=sid, path=path, blob=f["sha"])
        # No open pull request adds a refutation of the same step (open refutations are flagged by hand).
        refutation = f"QPCP/Refutations/{sid}.lean"
        for other in opened:
            if other.get("number") == n:
                continue
            theirs = pages(api, f"/pulls/{other['number']}/files")
            need(not any(x.get("filename") == refutation for x in theirs),
                 f"rule c: open pull request #{other['number']} adds a refutation of {sid}")

        # c. the step on main
        steps = loads_strict(must_file(api, "steps.json", M)[0])
        need(type(steps) is list, "steps.json on main is not a list")
        mine = [s for s in steps if type(s) is dict and s.get("id") == sid]
        need(len(mine) == 1, f"{sid} is not in steps.json on main")
        mapping = loads_strict(must_file(api, "step-issues.json", M)[0])
        need(mapping.get("repository_id") == rid, "step-issues.json on main names another repository")
        issue_n = (mapping.get("steps") or {}).get(sid)
        need(type(issue_n) is int and issue_n > 0, f"{sid} has no issue in step-issues.json on main")
        statements = file_at(api, "QPCP/Statements.lean", M)
        need(statements is not None and re.search(rf"^def {sid} : Prop :=", statements[0].decode(), re.M) is not None,
             f"{sid} has no statement on main")
        need(file_at(api, f"QPCP/Proofs/{sid}.lean", M) is None, f"{sid} is already proved on main")
        need(file_at(api, f"QPCP/Refutations/{sid}.lean", M) is None, f"{sid} is refuted on main")
        retired = file_at(api, "retired.json", M)
        retired = loads_strict(retired[0]) if retired else []
        need(type(retired) is list, "retired.json on main is not a list")
        need(mine[0].get("retired") is not True and sid not in retired, f"{sid} is retired")
        issue = api.get(f"/issues/{issue_n}")
        need("pull_request" not in issue and issue.get("number") == issue_n, f"#{issue_n} is not an issue")
        need(issue.get("state") == "open", f"{sid}'s issue #{issue_n} is closed")
        issue_labels = {l.get("name") for l in issue.get("labels") or []}
        need("disputed" not in issue_labels and "retired" not in issue_labels, f"{sid}'s issue is disputed or retired")

        # e. holds and claims
        reviews = effective_reviews(pages(api, f"/pulls/{n}/reviews"))
        need(not any(r["state"] == "CHANGES_REQUESTED" for r in reviews), "rule e: a review requests changes")
        labels = sorted(l.get("name") for l in pr.get("labels") or [])
        held = sorted(set(labels) & set(HOLD_LABELS))
        need(not held, f"rule e: the pull request is held by the label {', '.join(held)}")
        holders = {a.get("id") for a in issue.get("assignees") or []}
        need(holders <= {author_id}, f"{sid} is claimed by another account")

        # f. the eligibility model, on a snapshot of these same reads
        commits = pages(api, f"/pulls/{n}/commits")
        need(pr.get("commits") == len(commits), "the commits were not listed completely")
        refs = api.closing_issues(n)
        cl = (((refs or {}).get("data") or {}).get("repository") or {}).get("pullRequest") or {}
        cl = cl.get("closingIssuesReferences") or {}
        nodes = cl.get("nodes")
        need(type(nodes) is list and cl.get("totalCount") == len(nodes), "the closing issues could not be read completely")
        need(all((x.get("repository") or {}).get("databaseId") == rid for x in nodes),
             "it would close an issue in another repository")
        try:
            listed = maintainers.parse(must_file(api, "maintainers.json", M)[0])
        except maintainers.ListError as e:
            raise No(f"maintainers.json on main is invalid ({e})")
        is_maint = maintainers.is_maintainer(author_id, listed)
        check_blob = must_file(api, CHECK_WORKFLOW, M)[1]
        snap = {
            "schema": model.SCHEMA, "captured_at": now,
            "repository": {"id": rid, "full_name": repo["full_name"]},
            "main": {"sha": M, "workflow_blob": check_blob},
            "pr": {"number": n, "state": "open", "draft": False, "base_ref": TARGET, "base_sha": pr["base"]["sha"],
                   "head_sha": H, "head_ref": pr["head"].get("ref") or "",
                   "head_repo": (pr["head"].get("repo") or {}).get("full_name"), "author_id": str(author_id),
                   "author_is_maintainer": is_maint is True, "generation": None,
                   "changed_files": pr["changed_files"],
                   "files": [{"filename": path, "status": "added", "sha": f["sha"]}], "listing_complete": True,
                   "body": pr.get("body") or "", "labels": labels,
                   "closing_issues": sorted(x["number"] for x in nodes), "closing_issues_complete": True,
                   "effective_reviews": reviews,
                   "commits": [{"sha": c["sha"], "message": (c.get("commit") or {}).get("message") or ""} for c in commits]},
            "steps": {sid: {"statement_at_M": True, "retired": False, "disputed": False, "issue": issue_n,
                            "status": "open"}},
            "claims": {"complete": False, "watermark": None, "provenance": None, "observed_at": None,
                       "expires_at": None, "holders": {}},
            "other_results": [], "evidence": None,
            "system": {"enabled": False, "kill_switch": None, "server_gate": False, "issue_mapping": None, "health": None},
        }
        d = model.decide(snap, allow_maintainer=True)
        blocking = [r for r in d["case_reasons"] if r not in WAIVED]
        need(d["decision"] in ("eligible", "wait") and not blocking,
             f"the eligibility model says {d['decision']}: " + "; ".join(blocking[:5]))
        out["facts"]["model"] = {"decision": d["decision"], "waived": sorted(set(d["case_reasons"]) & WAIVED)}

        # g. the daily cap
        recent = merged_by_workflow(api, now)
        out["facts"]["cap"] = {"cap": cap, "merged_by_workflow_24h": recent}
        need(recent < cap, f"the daily cap is reached ({recent} of {cap} in the last 24 hours)")

        # h. main is not red: the newest verdict of verify-main on main is success
        out["facts"]["verify_main"] = need_main_green(api)

        # i. the check is recent: its run was created (by the event that fixed the merge commit it tested;
        # a re-run keeps both) at most CHECK_MAX_AGE_DAYS before now
        made = instant(run.get("created_at"))   # the run's own creation, never an attempt's (run_started_at)
        need(made is not None, "rule i: when the check run was created could not be read")
        need(instant(now) - made <= datetime.timedelta(days=CHECK_MAX_AGE_DAYS),
             f"rule i: the check run {run['id']} was created at {made:%Y-%m-%d %H:%M} UTC, more than "
             f"{CHECK_MAX_AGE_DAYS} days ago, so it may have tested against a much older main: for a new check, "
             "the contributor pushes a commit, or a maintainer closes and reopens the pull request "
             "(re-running the old run is not enough: it tests the same merge commit again)")
        out["merge"] = True
    except No as e:
        out["reasons"].append(str(e))
    except (NotFound, ApiError) as e:
        out["reasons"].append(f"a read failed, so nothing is done ({e})")
    except (KeyError, TypeError, ValueError, AttributeError, IndexError, UnicodeDecodeError) as e:
        out["reasons"].append(f"an answer had an unexpected shape ({e.__class__.__name__}), so nothing is done")
    return out


# ---------------------------------------------------------------- the one write

def act(api, decision):
    """Merge once, pinned to the head; then dispatch verify-main and status. Returns an exit code."""
    n, H = decision["pr"], decision["head"]
    try:
        r = api.merge(n, H)
        merged = type(r) is dict and r.get("merged") is True
        if not merged:
            print(log_safe(f"#{n}: GitHub did not merge it: {r!r}"[:500]))
            return 1
    except Refused as e:
        print(log_safe(f"#{n}: GitHub refused the merge ({e}); not retried"))
        return 1
    except ApiError as e:
        # Uncertain: read once, never merge again.
        try:
            after = api.get(f"/pulls/{n}")
        except (ApiError, NotFound) as e2:
            print(log_safe(f"#{n}: the merge reply was lost ({e}) and the pull request could not be read ({e2}); "
                           "check it by hand; not retried"))
            return 1
        if not (after.get("merged") is True and (after.get("head") or {}).get("sha") == H):
            print(log_safe(f"#{n}: the merge reply was lost ({e}) and the pull request is not merged; not retried"))
            return 1
        print(f"#{n}: the merge reply was lost, but a read shows it merged at {H}")
    print(f"#{n}: merged at head {H} with a merge commit")
    failed = []
    for wf in DISPATCH:
        try:
            status = api.dispatch(wf, {"pr": str(n), "event": "merged"}) if wf == "triage.yml" else api.dispatch(wf)
            ok = status == 204
        except (ApiError, Refused) as e:
            ok, status = False, str(e)
        print(f"dispatch {wf}: {'started' if ok else 'FAILED (' + str(status) + ')'}")
        if not ok:
            failed.append(wf)
    if failed:
        print(f"::error::merged #{n}, but dispatching {', '.join(failed)} failed: start it by hand"
              + (f" (triage: pr {n}, event merged)" if "triage.yml" in failed else ""))
        return 1
    return 0


def sweep(api, env, now, cmd):
    """On schedule: the oldest open proof pull requests, one merge at most, under evaluate's rules."""
    try:
        need(env.get("PROOF_MERGE") == "on", "the switch is off (repository variable PROOF_MERGE is not \"on\")")
        cap = parse_cap(env.get("PROOF_MERGE_CAP"))
        recent = merged_by_workflow(api, now)
        need(recent < cap, f"the daily cap is reached ({recent} of {cap} in the last 24 hours)")
        need_main_green(api)
        opened = sorted(pages(api, "/pulls?state=open"), key=lambda p: p["number"])
        candidates = []
        for p in opened:
            if len(candidates) == SWEEP_MAX:
                break
            if p.get("draft") is not False or (p.get("base") or {}).get("ref") != TARGET:
                continue
            files = pages(api, f"/pulls/{p['number']}/files")
            if len(files) == 1 and files[0].get("status") == "added" and type(files[0].get("filename")) is str \
                    and PROOF.fullmatch(files[0]["filename"]):
                candidates.append(p["number"])
    except No as e:
        print(log_safe(f"nothing to do: {e}"))
        return 0
    except (NotFound, ApiError) as e:
        print(log_safe(f"nothing to do: a read failed, so nothing is done ({e})"))
        return 0
    except (KeyError, TypeError, ValueError, AttributeError, IndexError) as e:
        print(f"nothing to do: an answer had an unexpected shape ({e.__class__.__name__}), so nothing is done")
        return 0
    print(f"schedule: considering, oldest first: {', '.join('#' + str(n) for n in candidates) or 'none'}")
    for n in candidates:
        d = evaluate(api, dict(env, EVENT_NAME="workflow_dispatch", INPUT_PR=str(n), RUN_ID="", RUN_HEAD_SHA=""), now)
        print(log_safe(json.dumps(d, sort_keys=True)))
        if d["merge"]:
            if cmd == "plan":
                print(f"plan: would merge #{d['pr']} at {d['head']} (plan never writes)")
                return 0
            return act(api, d)
    print("nothing to do: no candidate passed")
    return 0


def main(argv, api=None, env=None, now=None):
    if len(argv) != 1 or argv[0] not in ("plan", "merge"):
        print("usage: proof_merge.py plan|merge", file=sys.stderr)
        return 2
    env = dict(os.environ) if env is None else env
    now = now or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    api = api or Api(env["GITHUB_REPOSITORY"], env["GH_TOKEN"])
    if env.get("EVENT_NAME") == "schedule":
        return sweep(api, env, now, argv[0])
    d = evaluate(api, env, now)
    print(log_safe(json.dumps(d, sort_keys=True)))
    if not d["merge"]:
        print(log_safe(f"nothing to do: {'; '.join(d['reasons'])}"))
        return 0
    if argv[0] == "plan":
        print(f"plan: would merge #{d['pr']} at {d['head']} (plan never writes)")
        return 0
    return act(api, d)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
