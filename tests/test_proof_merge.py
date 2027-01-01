#!/usr/bin/env python3
"""The interim proof merger (scripts/proof_merge.py, .github/workflows/proof-merge.yml). No network:
every answer comes from a stand-in API.

    python3 -I tests/test_proof_merge.py

  1. The workflow: triggers (workflow_run of check, completed; hourly schedule; workflow_dispatch with a
     pull request number); exactly three write permissions (contents, pull-requests, actions) and one read (issues), and
     nothing else; one job; one
     concurrency group, never cancelling; the switch is the first step and every later step runs only
     if it said on; the switch step itself, executed; main is checked out, never a pull request, without
     credentials; the script runs with python3 -I. verify-main and status accept workflow_dispatch, and
     triage accepts it with the inputs pr and event.
  2. The positive path: one merge, a merge commit pinned to the tested head, then verify-main, status and
     triage (pr, event merged) dispatched. `plan` never writes.
  3. Rules a to g: each has a passing case (the positive path, plus named variants) and refusing cases,
     with nothing written. Among them: a second changed file, a modified or renamed file, paths like
     QPCP/Proofs/../Statements.lean and QPCP/Proofs/S001.lean.bak, an already proved step, a moved head,
     two pull requests at one head, the switch off, and the cap reached.
  4. The model: a maintainer's pull request passes only through the explicit allow_maintainer parameter;
     the model's default is unchanged; its manual reasons (another issue closed, a closing keyword in a
     commit) block; only the three named waits are waived.
  5. After the decision: a refused merge is not retried and nothing is dispatched; a lost reply is read
     once (merged: dispatch; not merged: fail); a failed dispatch fails the run loudly, and a failed triage
     dispatch says how to start it by hand.
  6. On schedule: nothing is listed once the cap is reached; otherwise open proof pull requests into main,
     not drafts, are decided oldest first, at most SWEEP_MAX, each through the dispatch path, and at most
     one is merged: with two passing candidates, the run stops after the first merge.
  7. Rules h (main is not red) and i (the check is at most CHECK_MAX_AGE_DAYS old), on every path: the
     newest verdict of verify-main decides; skipped and unfinished runs, and cancelled runs a newer run
     superseded, are passed over; a cancelled run not superseded (a timeout) and every other conclusion
     refuses, and an empty, failed or odd listing refuses; a check created inside the bound
     passes and one outside it refuses, even after a re-run; the hourly path stops before reading candidates.
"""

import base64
import copy
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("qpcp_proof_merge", ROOT / "scripts" / "proof_merge.py")
PM = importlib.util.module_from_spec(spec)
spec.loader.exec_module(PM)

fails = 0


def check(desc, okay, detail=""):
    global fails
    fails += not okay
    print(f"  {'ok  ' if okay else 'FAIL'}  {desc}" + ("" if okay else f": {str(detail)[:900]}"))


REPO, RID = "qpcpconjecture/qpcp-proofs", 1469443592
M, H, OTHER = "a" * 40, "b" * 40, "c" * 40
BLOB, TREE0, TREE1, TREE2 = "d" * 40, "e" * 40, "f" * 40, "1" * 40
PR, ISSUE, AUTHOR, MAINT = 4242, 77, 999, 40625465
NOW = "2026-12-27T12:00:00Z"
WF_ID, RUN = 11, 500
VM = ".github/workflows/verify-main.yml"


def vt(i, seconds=0):
    """A time for verify-main run i: run 800 is created at 08:00, each next id a minute later."""
    import datetime
    t = datetime.datetime(2026, 12, 27, 8, 0, 0) + datetime.timedelta(minutes=i - 800, seconds=seconds)
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def vrun(i, conclusion="success", status="completed", **kv):
    # By default each run was last updated a second before the next id was created: the pattern of a waiting
    # run superseded (cancelled) by a newer one.
    return dict({"id": i, "path": VM, "head_branch": "main", "status": status, "conclusion": conclusion,
                 "run_attempt": 1, "created_at": vt(i), "updated_at": vt(i + 1, -1)}, **kv)
CHECK_BYTES = (ROOT / ".github/workflows/check.yml").read_bytes()


def blob_id(data):
    import hashlib
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def world():
    maint = json.dumps([{"id": MAINT, "login_at_review": "maintainer"}], indent=2) + "\n"
    return {
        "repo": {"id": RID, "full_name": REPO, "default_branch": "main"},
        "main": M,
        "files": {"steps.json": json.dumps([{"id": "S001"}, {"id": "S777"}]),
                  "step-issues.json": json.dumps({"repository_id": RID, "schema": "qpcp-step-issues/1",
                                                  "steps": {"S001": 1, "S777": ISSUE}}),
                  "QPCP/Statements.lean": "def S001 : Prop :=\n  True\n\ndef S777 : Prop :=\n  True\n",
                  "QPCP/Proofs/S001.lean": "-- merged\n", "retired.json": "[]\n", "maintainers.json": maint,
                  ".github/workflows/check.yml": CHECK_BYTES.decode()},
        "workflow": {"id": WF_ID, "path": PM.CHECK_WORKFLOW},
        "runs": [{"id": RUN, "head_sha": H, "workflow_id": WF_ID, "path": PM.CHECK_WORKFLOW, "event": "pull_request",
                  "status": "completed", "conclusion": "success", "repository": {"id": RID}, "run_attempt": 1,
                  "created_at": "2026-12-27T11:00:00Z", "pull_requests": [{"number": PR, "base": {"ref": "main", "repo": {"id": RID}}}]}],
        "jobs": [{"name": "merge group", "conclusion": "success", "run_attempt": 1},
                 {"name": "route", "conclusion": "success", "run_attempt": 1},
                 {"name": "pull request", "conclusion": "success", "run_attempt": 1},
                 {"name": "check", "conclusion": "success", "run_attempt": 1}],
        "open": [{"number": PR, "head": {"sha": H}, "base": {"ref": "main"}, "draft": False},
                 {"number": 10, "head": {"sha": OTHER}, "base": {"ref": "main"}, "draft": False}],
        "pull": {"number": PR, "state": "open", "merged": False, "draft": False,
                 "base": {"ref": "main", "sha": M, "repo": {"id": RID}},
                 "head": {"sha": H, "ref": "proof-s777", "repo": {"full_name": "someone/qpcp-proofs"}},
                 "user": {"id": AUTHOR}, "changed_files": 1, "commits": 1, "labels": [], "body": "Closes #77"},
        "pr_files": [{"filename": "QPCP/Proofs/S777.lean", "status": "added", "sha": BLOB}],
        "trees": {TREE0: [{"path": "QPCP", "type": "tree", "sha": TREE1}, {"path": "README.md", "type": "blob", "mode": "100644", "sha": OTHER}],
                  TREE1: [{"path": "Proofs", "type": "tree", "sha": TREE2}],
                  TREE2: [{"path": "S777.lean", "type": "blob", "mode": "100644", "sha": BLOB}]},
        "issue": {"number": ISSUE, "state": "open", "labels": [{"name": "step"}], "assignees": []},
        "reviews": [],
        "commits": [{"sha": H, "commit": {"message": "Prove S777"}}],
        "closing": {"totalCount": 1, "nodes": [{"number": ISSUE, "repository": {"databaseId": RID}}]},
        "closed": [],
        "other_files": {10: [{"filename": "QPCP/Proofs/S001.lean", "status": "added"}]},
        "merged_by": {},
        "merge_reply": {"merged": True, "sha": "9" * 40},
        "dispatch_status": 204,
        "verify_runs": [vrun(800)],
    }


class Fake:
    def __init__(self, w):
        self.w, self.merges, self.dispatches, self.gets, self.inputs = w, [], [], [], []
        self.merge_error = None
        self.after_merge = None

    def get(self, path):
        self.gets.append(path)
        w = self.w
        base, _, query = path.partition("?")
        q = dict(x.split("=", 1) for x in query.split("&") if "=" in x)
        page = int(q.get("page", "1"))
        if base == "":
            return w["repo"]
        if base == "/branches/main":
            return {"commit": {"sha": w["main"]}}
        if base == "/actions/workflows/check.yml":
            return w["workflow"]
        m = re.fullmatch(r"/actions/runs/(\d+)", base)
        if m:
            hit = [r for r in w["runs"] if str(r["id"]) == m.group(1)]
            if not hit:
                raise PM.NotFound(path)
            return hit[0]
        if base == "/actions/workflows/verify-main.yml/runs":
            # Ignores the query's filters: the script's own filtering is what is tested.
            got = w["verify_runs"]
            if isinstance(got, Exception):
                raise got
            return got if not isinstance(got, list) else {"workflow_runs": got if page == 1 else []}
        if base == f"/actions/workflows/{WF_ID}/runs":
            listed = w.get("listed_runs", w["runs"])
            return {"workflow_runs": [r for r in listed if r["head_sha"] == q.get("head_sha")] if page == 1 else []}
        m = re.fullmatch(r"/actions/runs/(\d+)/attempts/(\d+)/jobs", base)
        if m:
            return {"jobs": w["jobs"] if page == 1 else []}
        if base == "/pulls" and q.get("state") == "open":
            return w["open"][(page - 1) * 100: page * 100]
        if base == "/pulls" and q.get("state") == "closed":
            return w["closed"][(page - 1) * 100: page * 100]
        m = re.fullmatch(r"/pulls/(\d+)", base)
        if m:
            n = int(m.group(1))
            if n == PR:
                return w["pull"]
            if n in w.get("extra_pulls", {}):
                return w["extra_pulls"][n]
            if n in w["merged_by"]:
                by = w["merged_by"][n]
                if by == "<absent>":
                    return {"number": n}
                return {"number": n, "merged_by": {"login": by} if isinstance(by, str) or by is None else by}
            return {"number": n, "head": {"sha": OTHER}}
        if base == f"/pulls/{PR}/files":
            return w["pr_files"] if page == 1 else []
        m = re.fullmatch(r"/pulls/(\d+)/files", base)
        if m:
            got = w["other_files"].get(int(m.group(1)), [])
            if isinstance(got, Exception):
                raise got
            return got[(page - 1) * 100: page * 100]
        if base == f"/pulls/{PR}/reviews":
            return w["reviews"] if page == 1 else []
        if base == f"/pulls/{PR}/commits":
            return w["commits"] if page == 1 else []
        if base == f"/issues/{ISSUE}":
            return w["issue"]
        m = re.fullmatch(r"/git/commits/([0-9a-f]{40})", base)
        if m:
            return {"tree": {"sha": TREE0}}
        m = re.fullmatch(r"/git/trees/([0-9a-f]{40})", base)
        if m:
            return {"tree": w["trees"][m.group(1)], "truncated": False}
        m = re.fullmatch(r"/contents/(.+)", base)
        if m:
            assert q.get("ref") == w["main"], path
            if m.group(1) not in w["files"]:
                raise PM.NotFound(path)
            data = w["files"][m.group(1)].encode()
            return {"type": w.get("content_type", {}).get(m.group(1), "file"), "encoding": "base64", "content": base64.b64encode(data).decode(), "sha": blob_id(data)}
        raise PM.NotFound(path)

    def closing_issues(self, n):
        return {"data": {"repository": {"pullRequest": {"closingIssuesReferences": self.w["closing"]}}}}

    def merge(self, n, sha):
        self.merges.append((n, sha))
        if self.merge_error:
            raise self.merge_error
        if self.after_merge:
            self.after_merge(self.w)
        return self.w["merge_reply"]

    def dispatch(self, wf, inputs=None):
        self.dispatches.append(wf)
        self.inputs.append(inputs)
        st = self.w["dispatch_status"]
        if isinstance(st, Exception):
            raise st
        return st[wf] if isinstance(st, dict) else st


ENV = {"GITHUB_REPOSITORY": REPO, "PROOF_MERGE": "on", "PROOF_MERGE_CAP": "", "EVENT_NAME": "workflow_run",
       "RUN_ID": str(RUN), "RUN_HEAD_SHA": H, "INPUT_PR": ""}


def run(w=None, env=None, cmd="merge", fake=None):
    f = fake or Fake(w if w is not None else world())
    e = dict(ENV, **(env or {}))
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = PM.main([cmd], api=f, env=e, now=NOW)
    return rc, f, buf.getvalue()


DISPATCHED = ["verify-main.yml", "status.yml", "triage.yml"]


def merged(f):
    return (f.merges == [(PR, H)] and f.dispatches == DISPATCHED
            and f.inputs == [None, None, {"pr": str(PR), "event": "merged"}])


def passes(name, mut=None, env=None):
    w = world()
    if mut:
        mut(w)
    rc, f, out = run(w, env)
    check(f"pass: {name}: merged once at the head, then both dispatched", rc == 0 and merged(f), out[-700:])


def refused(name, mut=None, env=None, contains=""):
    w = world()
    if mut:
        mut(w)
    rc, f, out = run(w, env)
    check(f"refuse: {name}" + (f" ({contains})" if contains else ""),
          rc == 0 and not f.merges and not f.dispatches and "nothing to do" in out and contains in out, out[-700:])


# ------------------------------------------------------------------ 1. the workflow

def test_workflow():
    wf = (ROOT / ".github/workflows/proof-merge.yml").read_text()
    code = "\n".join(l for l in wf.splitlines() if not l.lstrip().startswith("#"))
    on = re.search(r"^on:\n((?:  .*\n)+)", code + "\n", re.M).group(1)
    check("1. triggers: workflow_run of check on completion, an hourly schedule, and workflow_dispatch with a pr "
          "input; nothing else",
          on == "  workflow_run:\n    workflows: [check]\n    types: [completed]\n  schedule:\n    - cron: \"41 * * * *\"\n"
                "  workflow_dispatch:\n    inputs:\n"
                "      pr:\n        description: \"The pull request number to consider\"\n        required: true\n"
                "        type: string\n", on)
    perms = [l.strip() for l in code.splitlines() if re.match(r"^\s*(permissions|contents|pull-requests|actions|issues|"
                                                              r"statuses|checks|id-token|deployments|packages|pages|"
                                                              r"security-events|attestations|models|repository-projects):", l)]
    check("1. permissions: exactly three writes (contents, pull-requests, actions) and one read (issues), once, "
          "at the top; nothing else",
          perms == ["permissions:", "contents: write", "pull-requests: write", "actions: write", "issues: read"]
          and "\npermissions:\n  contents: write\n  pull-requests: write\n  actions: write\n  issues: read\n" in code, perms)
    jobs = re.findall(r"^  ([\w-]+):\s*$", code.split("\njobs:\n", 1)[1], re.M)
    check("1. one job", jobs == ["merge"], jobs)
    check("1. one concurrency group, never cancelling a run in progress",
          "\nconcurrency:\n  group: proof-merge\n  cancel-in-progress: false\n" in code)
    steps = re.split(r"\n      - ", code.split("    steps:\n", 1)[1])
    steps = [s for s in steps if s.strip()]
    first = steps[0]
    check("1. the first step is the switch, on PROOF_MERGE exactly \"on\"",
          first.lstrip("- ").startswith("name: The switch") and "id: switch" in first
          and "PROOF_MERGE: ${{ vars.PROOF_MERGE }}" in first and '[ "$PROOF_MERGE" = on ]' in first
          and "if:" not in first, first)
    check("1. every later step runs only if the switch said on",
          len(steps) == 3 and all("\n        if: steps.switch.outputs.on == 'true'\n" in "\n" + s + "\n" for s in steps[1:]), steps)
    co = steps[1]
    check("1. the checkout is main, without credentials, and the only `uses:` is the pinned checkout",
          "uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4" in co and "ref: main\n" in co + "\n"
          and "persist-credentials: false" in co and code.count("uses:") == 1, co)
    check("1. no pull request code: no other ref, no head_branch, head_sha or pull_request ref is checked out or fetched",
          code.count("ref:") == 1 and "git fetch" not in code and "head_branch" not in code
          and "pull_request_target" not in code and "refs/pull" not in code)
    check("1. the script runs with python3 -I, as `merge`, and is the only command",
          steps[2].rstrip().endswith("run: python3 -I scripts/proof_merge.py merge") and code.count("python3") == 1)
    check("1. event values reach the script through env only",
          "RUN_HEAD_SHA: ${{ github.event.workflow_run.head_sha }}" in steps[2]
          and "${{" not in steps[2].split("run:", 1)[1])
    sw = first.split("run: |\n", 1)[1]
    sw = "\n".join(l[4:] for l in sw.splitlines())
    for val, want in (("on", "on=true"), ("On", ""), ("", ""), ("on ", ""), ("yes", ""), ("true", "")):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t) / "o"
            out.write_text("")
            r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", sw],
                               env=dict(os.environ, PROOF_MERGE=val, GITHUB_OUTPUT=str(out)), capture_output=True, text=True)
            check(f"1. the switch step with PROOF_MERGE={val!r}: exit 0, output {want or 'nothing'}",
                  r.returncode == 0 and out.read_text().strip() == want, (r.returncode, out.read_text(), r.stderr))
    for name in ("verify-main.yml", "status.yml"):
        t = (ROOT / ".github/workflows" / name).read_text()
        check(f"1. {name} accepts workflow_dispatch", re.search(r"^  workflow_dispatch:", t, re.M) is not None)
    tr = (ROOT / ".github/workflows/triage.yml").read_text()
    check("1. triage.yml accepts workflow_dispatch with the inputs pr and event, and runs pr-merged for event merged",
          re.search(r"^  workflow_dispatch:\n    inputs:\n      pr:\n(?:        .*\n)+      event:\n", tr, re.M) is not None
          and "inputs.event" in tr and "merged) python3 -I scripts/triage.py pr-merged" in tr)
    check("1. the script is told the event's name, so a scheduled run takes the sweep path",
          "EVENT_NAME: ${{ github.event_name }}" in code)
    src0 = (ROOT / "scripts/proof_merge.py").read_text()
    check("1. the sweep decides each candidate through the dispatch path, with no run id or head of its own",
          'dict(env, EVENT_NAME="workflow_dispatch", INPUT_PR=str(n), RUN_ID="", RUN_HEAD_SHA="")' in src0)
    cy = (ROOT / ".github/workflows/check.yml").read_text()
    check("1. check.yml's attack-tests runs this suite", "run: python3 -I tests/test_proof_merge.py" in cy)
    writes = sorted(n for n in vars(PM.Api) if n in ("merge", "dispatch", "put", "post", "patch", "delete", "close",
                                                     "label", "comment"))
    check("1. the API's only writes are merge and dispatch", writes == ["dispatch", "merge"], writes)
    src = (ROOT / "scripts/proof_merge.py").read_text()
    check("1. the merge is a merge commit pinned to the head", '{"merge_method": "merge", "sha": sha}' in src)
    check("1. dispatches go to main, and only triage gets inputs (its pull request and event merged)",
          '{"ref": TARGET} if inputs is None else {"ref": TARGET, "inputs": inputs}' in src
          and 'api.dispatch(wf, {"pr": str(n), "event": "merged"}) if wf == "triage.yml" else api.dispatch(wf)' in src)


# ------------------------------------------------------------------ 2. the positive path

def test_positive():
    rc, f, out = run()
    check("2. an outside author's proof: one merge, pinned to the tested head", rc == 0 and f.merges == [(PR, H)], out)
    check("2. then verify-main, status and triage (pr, event merged) are dispatched, in that order", merged(f))
    rc, f, out = run(cmd="plan")
    check("2. plan: says it would merge, writes nothing", rc == 0 and not f.merges and not f.dispatches
          and f"would merge #{PR}" in out, out)
    passes("a manual dispatch for the pull request (the newest completed run for its head)",
           env={"EVENT_NAME": "workflow_dispatch", "INPUT_PR": str(PR), "RUN_ID": "", "RUN_HEAD_SHA": ""})


# ------------------------------------------------------------------ 3. rules a to g

def test_rules():
    def pull(**kv):
        return lambda w: w["pull"].update(kv)

    # switch
    for v in ("", "off", "On", "true"):
        rc, f, out = run(env={"PROOF_MERGE": v})
        check(f"refuse: the switch is {v!r}: nothing read, nothing written",
              rc == 0 and not f.merges and not f.dispatches and not f.gets and "switch is off" in out, out)

    # a
    refused("a. a draft", pull(draft=True), contains="draft")
    refused("a. closed", pull(state="closed"))
    refused("a. targets another branch", lambda w: w["pull"]["base"].update(ref="dev"), contains="target")
    refused("a. targets main of another repository", lambda w: w["pull"]["base"]["repo"].update(id=5))
    refused("a. two open pull requests with the one head",
            lambda w: w["open"].append({"number": 11, "head": {"sha": H}}), contains="2 open pull requests")
    refused("a. no open pull request at the head", lambda w: w.update(open=[]), contains="0 open pull requests")
    refused("a. the head moved after the check", lambda w: w["pull"]["head"].update(sha=OTHER), contains="moved")
    refused("a. a dispatch naming another pull request (closed, at the same head) than the open one at the head",
            lambda w: w.update(extra_pulls={12: {"number": 12, "state": "closed", "head": {"sha": H}}}),
            env={"EVENT_NAME": "workflow_dispatch", "INPUT_PR": "12"},
            contains="rule a: the requested pull request is not the one at the tested head")

    # b
    def files(*fs, changed=None):
        def m(w):
            w["pr_files"] = [dict({"status": "added", "sha": BLOB}, **x) for x in fs]
            w["pull"]["changed_files"] = len(fs) if changed is None else changed
        return m
    refused("b. a second changed file", files({"filename": "QPCP/Proofs/S777.lean"}, {"filename": "README.md"}),
            contains="rule b: it changes 2 files (2 listed), not 1")
    refused("b. one file listed, two counted", files({"filename": "QPCP/Proofs/S777.lean"}, changed=2),
            contains="rule b: it changes 2 files (1 listed), not 1")
    refused("b. a modified file", files({"filename": "QPCP/Proofs/S777.lean", "status": "modified"}), contains="rule b: the file is modified, not added")
    refused("b. a renamed file", files({"filename": "QPCP/Proofs/S777.lean", "status": "renamed",
                                        "previous_filename": "QPCP/Proofs/S778.lean"}))
    refused("b. an added file carrying a previous name", files({"filename": "QPCP/Proofs/S777.lean",
                                                                 "previous_filename": "x"}), contains="rename")
    for p in ("QPCP/Proofs/../Statements.lean", "QPCP/Proofs/S001.lean.bak", "QPCP/Refutations/S777.lean",
              "QPCP/Lemmas/L900.lean", "QPCP/Proofs/L900.lean", "QPCP/Proofs/S77.lean", "QPCP/Proofs/S777.lean ",
              "qpcp/Proofs/S777.lean", "QPCP/Proofs/sub/S777.lean", "QPCP/Statements.lean", ".github/workflows/x.yml"):
        refused(f"b. the path {p!r}", files({"filename": p}), contains="not QPCP/Proofs/S<N>.lean")
    refused("b. a reserved test id", lambda w: (files({"filename": "QPCP/Proofs/S900777.lean"})(w)), contains="reserved")
    refused("b. an executable file at the head", lambda w: w["trees"][TREE2][0].update(mode="100755"), contains="regular file")
    refused("b. a symlink at the head", lambda w: w["trees"][TREE2][0].update(mode="120000"), contains="regular file")
    refused("b. other bytes at the head than the listed blob", lambda w: w["trees"][TREE2][0].update(sha=OTHER))

    # c
    def put(path, text):
        return lambda w: w["files"].__setitem__(path, text)
    refused("c. a step already proved on main", put("QPCP/Proofs/S777.lean", "x"), contains="already proved")
    refused("c. a step refuted on main", put("QPCP/Refutations/S777.lean", "x"), contains="refuted")
    refused("c. a step retired in retired.json", put("retired.json", '["S777"]'), contains="retired")
    refused("c. a step retired in steps.json", put("steps.json", json.dumps([{"id": "S777", "retired": True}])), contains="retired")
    refused("c. a step not in steps.json", put("steps.json", json.dumps([{"id": "S001"}])), contains="not in steps.json")
    refused("c. no statement on main", put("QPCP/Statements.lean", "def S001 : Prop :=\n  True\n"), contains="no statement")
    refused("c. no issue in step-issues.json", put("step-issues.json", json.dumps({"repository_id": RID, "steps": {}})),
            contains="no issue")
    refused("c. step-issues.json of another repository",
            put("step-issues.json", json.dumps({"repository_id": 5, "steps": {"S777": ISSUE}})))
    refused("c. the step's issue is closed", lambda w: w["issue"].update(state="closed"), contains="closed")
    refused("c. the step's issue is disputed", lambda w: w["issue"]["labels"].append({"name": "disputed"}), contains="disputed")
    refused("c. the step's issue is labelled retired", lambda w: w["issue"]["labels"].append({"name": "retired"}))
    refused("c. steps.json missing on main", lambda w: w["files"].pop("steps.json"), contains="missing on main")

    # d
    def runm(**kv):
        return lambda w: w["runs"][0].update(kv)
    refused("d. check failed", runm(conclusion="failure"), contains="did not conclude success")
    refused("d. check still running", runm(status="in_progress", conclusion=None))
    refused("d. a run of another workflow", runm(workflow_id=12), contains="not of check.yml")
    refused("d. a push run, not a pull_request run", runm(event="push"))
    refused("d. a run in another repository", runm(repository={"id": 5}))
    refused("d. a newer check run exists for the head",
            lambda w: w["runs"].append(dict(w["runs"][0], id=RUN + 1, status="in_progress", conclusion=None)),
            contains="newer check run")
    refused("d. the pull request job succeeded in an earlier attempt only (a partial re-run)",
            lambda w: (w["runs"][0].update(run_attempt=2), w["jobs"][2].update(run_attempt=1),
                       w["jobs"][3].update(run_attempt=2), [j.update(run_attempt=2) for j in w["jobs"][:2]]),
            contains="did not succeed in attempt 2")
    passes("d. a full re-run, every job in attempt 2",
           lambda w: (w["runs"][0].update(run_attempt=2), [j.update(run_attempt=2) for j in w["jobs"]]))
    refused("d. the check job missing", lambda w: w["jobs"].pop())
    refused("d. the event's head is not the run's", env={"RUN_HEAD_SHA": OTHER})
    refused("d. a malformed run id", env={"RUN_ID": "5x"})
    refused("d. any other event", env={"EVENT_NAME": "push"})
    refused("d. a manual dispatch whose newest completed run failed",
            lambda w: w["runs"].append(dict(w["runs"][0], id=RUN + 1, conclusion="failure")),
            env={"EVENT_NAME": "workflow_dispatch", "INPUT_PR": str(PR)})
    refused("d. a manual dispatch with no completed run", runm(status="queued", conclusion=None),
            env={"EVENT_NAME": "workflow_dispatch", "INPUT_PR": str(PR)})

    # c: open refutations of the same step
    refused("c. another open pull request adds a refutation of the same step",
            lambda w: w["other_files"].update({10: [{"filename": "QPCP/Refutations/S777.lean", "status": "added"}]}),
            contains="rule c: open pull request #10 adds a refutation of S777")
    refused("c. ... also when it is one of several files there",
            lambda w: w["other_files"].update({10: [{"filename": "README.md", "status": "modified"},
                                                    {"filename": "QPCP/Refutations/S777.lean", "status": "added"}]}),
            contains="adds a refutation of S777")
    passes("c. an open refutation of another step", lambda w: w["other_files"].update(
        {10: [{"filename": "QPCP/Refutations/S778.lean", "status": "added"}]}))
    passes("c. an open proof of another step", lambda w: w["other_files"].update(
        {10: [{"filename": "QPCP/Proofs/S778.lean", "status": "added"}]}))
    # Before the cap is raised (first live run, 27 December 2026): the refutation rule's edges, and two more.
    refut = [{"filename": "QPCP/Refutations/S777.lean", "status": "added"}]
    refused("c. a DRAFT open pull request adds a refutation of the same step",
            lambda w: (w["open"].append({"number": 11, "head": {"sha": "2" * 40}, "base": {"ref": "main"}, "draft": True}),
                       w["other_files"].update({11: refut})),
            contains="rule c: open pull request #11 adds a refutation of S777")
    refused("c. the refutation is on page 2 of the other pull request's files",
            lambda w: w["other_files"].update({10: [{"filename": f"docs/f{i}.md", "status": "added"} for i in range(100)] + refut}),
            contains="rule c: open pull request #10 adds a refutation of S777")
    refused("c. the refuting pull request is on page 2 of the open pull requests",
            lambda w: (w["open"].extend({"number": 1000 + i, "head": {"sha": "3" * 40}, "base": {"ref": "main"}, "draft": False}
                                        for i in range(99)),
                       w["open"].append({"number": 2000, "head": {"sha": "4" * 40}, "base": {"ref": "main"}, "draft": False}),
                       w["other_files"].update({2000: refut})),
            contains="rule c: open pull request #2000 adds a refutation of S777")
    refused("c. another open pull request's files could not be read (fails closed)",
            lambda w: w["other_files"].update({10: PM.ApiError("GET /pulls/10/files: HTTP 502")}),
            contains="a read failed, so nothing is done")
    refused("d. the run has a newer attempt than the one read",
            lambda w: w.update(listed_runs=[dict(w["runs"][0], run_attempt=2)]), contains="the run has a newer attempt")
    refused("c. a file on main that the API answers as another type than a file (a symlink)",
            lambda w: w.update(content_type={"QPCP/Statements.lean": "symlink"}),
            contains="QPCP/Statements.lean at aaaaaaa is not a regular file in the API's answer")
    refused("c. the proof's path on main answered as a folder (type dir), not absent",
            lambda w: (w["files"].update({"QPCP/Proofs/S777.lean": ""}), w.update(content_type={"QPCP/Proofs/S777.lean": "dir"})),
            contains="not a regular file in the API's answer")

    # d: the run's named base, and a skipped job
    refused("d. the check run names a base other than main",
            lambda w: w["runs"][0]["pull_requests"][0]["base"].update(ref="dev"),
            contains="rule d: the check run names a base other than main")
    refused("d. the check run names main of another repository",
            lambda w: w["runs"][0]["pull_requests"][0]["base"]["repo"].update(id=5), contains="rule d")
    refused("d. the check run has no pull request list", lambda w: w["runs"][0].pop("pull_requests"))
    passes("d. a fork's run names no pull request (an empty list)", lambda w: w["runs"][0].update(pull_requests=[]))
    refused("d. a run that succeeded while its \"pull request\" job was skipped",
            lambda w: w["jobs"][2].update(conclusion="skipped"),
            contains="the job 'pull request' did not succeed in attempt 1")

    # e
    rv = lambda u, s, t, i: {"user": {"login": u}, "state": s, "submitted_at": t, "id": i}
    refused("e. a review requests changes", lambda w: w.update(reviews=[rv("r", "CHANGES_REQUESTED", "2026-12-27T01:00:00Z", 1)]),
            contains="rule e: a review requests changes")
    passes("e. changes requested, then approved by the same reviewer",
           lambda w: w.update(reviews=[rv("r", "CHANGES_REQUESTED", "2026-12-27T01:00:00Z", 1),
                                       rv("r", "APPROVED", "2026-12-27T02:00:00Z", 2)]))
    passes("e. a comment-only review", lambda w: w.update(reviews=[rv("r", "COMMENTED", "2026-12-27T01:00:00Z", 1)]))
    for lab in ("disputed", "needs-maintainer"):
        refused(f"e. the label {lab}", lambda w, lab=lab: w["pull"]["labels"].append({"name": lab}), contains="rule e: the pull request is held by the label")
    passes("e. another label", lambda w: w["pull"]["labels"].append({"name": "proof"}))
    refused("e. the step is claimed by another account", lambda w: w["issue"]["assignees"].append({"id": 5}),
            contains="claimed by another")
    passes("e. the step is claimed by the author", lambda w: w["issue"]["assignees"].append({"id": AUTHOR}))

    # f (the model): more in section 4
    refused("f. the body closes another issue too", lambda w: w["closing"].update(
        totalCount=2, nodes=[{"number": ISSUE, "repository": {"databaseId": RID}}, {"number": 78, "repository": {"databaseId": RID}}]),
        contains="eligibility model says manual")
    refused("f. a commit message carries a closing keyword",
            lambda w: w["commits"][0]["commit"].update(message="fixes #5"), contains="closing keyword")
    refused("f. it closes an issue in another repository", lambda w: w["closing"]["nodes"].append(
        {"number": 3, "repository": {"databaseId": 5}}) or w["closing"].update(totalCount=2), contains="another repository")
    refused("f. it closes no issue at all", lambda w: w.update(closing={"totalCount": 0, "nodes": []}))
    refused("f. the closing list is incomplete", lambda w: w["closing"].update(totalCount=2))
    refused("f. the commits are not listed completely", pull(commits=2))
    refused("f. maintainers.json on main is invalid", put("maintainers.json", "[]"), contains="maintainers.json")

    # g
    def merged_recently(*who):
        def m(w):
            for i, (login, when) in enumerate(who):
                n = 900 + i
                w["closed"].append({"number": n, "merged_at": when, "updated_at": when})
                w["merged_by"][n] = login
        return m
    refused("g. the cap (default 1) is reached by a merge 2 hours ago", merged_recently((PM.BOT, "2026-12-27T10:00:00Z")),
            contains="daily cap is reached (1 of 1")
    passes("g. cap 2 with one merge in the last 24 hours", merged_recently((PM.BOT, "2026-12-27T10:00:00Z")),
           env={"PROOF_MERGE_CAP": "2"})
    passes("g. a merge by a person does not count", merged_recently(("maintainer", "2026-12-27T10:00:00Z")))
    passes("g. a merge 25 hours ago does not count", merged_recently((PM.BOT, "2026-12-26T11:00:00Z")))
    refused("g. cap 2 with two merges", merged_recently((PM.BOT, "2026-12-27T10:00:00Z"), (PM.BOT, "2026-12-27T09:00:00Z")),
            env={"PROOF_MERGE_CAP": "2"}, contains="2 of 2")
    passes("g. cap 30 (the maximum)", env={"PROOF_MERGE_CAP": "30"})
    for bad in ("0", "31", "x", "1.5", " 1", "01", "-1"):
        refused(f"g. the cap {bad!r} is not a whole number from 1 to 30", env={"PROOF_MERGE_CAP": bad}, contains="PROOF_MERGE_CAP")
    for name, by in (("missing", "<absent>"), ("null", None), ("without a login", {"id": 5}),
                     ("a login that is not a login", "two words"), ("an empty login", ""),
                     ("a login that is not text", {"login": 7})):
        refused(f"g. fail closed: a merge in the window whose merged_by is {name}",
                merged_recently((by, "2026-12-27T10:00:00Z")), env={"PROOF_MERGE_CAP": "30"},
                contains="who merged it is missing or not recognised")
    passes("g. a merged_by that is missing on a merge older than the window is not read",
           merged_recently(("<absent>", "2026-12-26T11:00:00Z")))
    refused("g. a listing that does not end within its bound",
            lambda w: w.update(closed=[{"number": 5000 + i, "merged_at": None, "updated_at": "2026-12-27T11:00:00Z"}
                                       for i in range(100 * PM.MAX_PAGES)]), contains="could not be listed completely")

    # unexpected answers
    class Broken(Fake):
        def get(self, path):
            if path.startswith("/issues/"):
                raise PM.ApiError("GET /issues: HTTP 403")
            return super().get(path)
    rc, f, out = run(fake=Broken(world()))
    check("refuse: a read that fails (for example the step issue): nothing done",
          rc == 0 and not f.merges and "a read failed" in out, out[-400:])
    refused("an answer of an unexpected shape", lambda w: w["pull"].update(base=None))


# ------------------------------------------------------------------ 4. the model

def test_model():
    seen = []
    orig = PM.model.decide

    def spy(s, allow_maintainer=False):
        seen.append((copy.deepcopy(s), allow_maintainer))
        return orig(s, allow_maintainer=allow_maintainer)
    PM.model.decide = spy
    try:
        w = world()
        w["pull"]["user"]["id"] = MAINT
        rc, f, out = run(w)
        check("4. a maintainer's proof is merged (the merger passes allow_maintainer=True)", merged(f) and seen
              and seen[-1][1] is True and seen[-1][0]["pr"]["author_is_maintainer"] is True, out[-500:])
        snap = seen[-1][0]
        check("4. the model's default still refuses a maintainer's pull request",
              orig(snap)["decision"] == "refuse"
              and "a maintainer's pull request: merged by hand" in orig(snap)["case_reasons"])
        d = orig(snap, allow_maintainer=True)
        check("4. with the parameter, the model waits only for the three waived inputs",
              d["decision"] == "wait" and set(d["case_reasons"]) == PM.WAIVED, d["case_reasons"])
        check("4. allow_maintainer must be exactly True", orig(snap, allow_maintainer=1)["decision"] == "refuse")
        s2 = copy.deepcopy(snap)
        s2["pr"]["author_is_maintainer"] = False
        check("4. an outside author's snapshot: the same waits", set(orig(s2)["case_reasons"]) == PM.WAIVED)
    finally:
        PM.model.decide = orig
    check("4. exactly three waits are waived", len(PM.WAIVED) == 3)
    mt = (ROOT / "tests/test_automerge_model.py").read_text()
    check("4. the model's own suite still runs unchanged in attack-tests",
          "run: python3 -I tests/test_automerge_model.py" in (ROOT / ".github/workflows/check.yml").read_text() and mt)


# ------------------------------------------------------------------ 5. after the decision

def test_after():
    f = Fake(world())
    f.merge_error = PM.Refused("PUT merge: HTTP 405")
    rc, f, out = run(fake=f)
    check("5. a refused merge: exit 1, one attempt, nothing dispatched", rc == 1 and len(f.merges) == 1 and not f.dispatches, out)
    f = Fake(world())
    f.merge_error = PM.ApiError("PUT merge: timeout")
    f.w["pull"]["merged"] = False
    rc, f, out = run(fake=f)
    check("5. a lost reply, and a read shows it not merged: exit 1, never retried, nothing dispatched",
          rc == 1 and len(f.merges) == 1 and not f.dispatches, out)
    f = Fake(world())
    f.merge_error = PM.ApiError("PUT merge: timeout")
    orig_get = f.get

    def after_get(path, n=[0]):
        r = orig_get(path)
        if path == f"/pulls/{PR}" and f.merges:
            r = dict(r, merged=True)
        return r
    f.get = after_get
    rc, f, out = run(fake=f)
    check("5. a lost reply, and a read shows it merged at the head: both dispatched, never merged again",
          rc == 0 and len(f.merges) == 1 and f.dispatches == DISPATCHED, out)
    w = world()
    w["merge_reply"] = {"merged": False, "message": "no"}
    rc, f, out = run(w)
    check("5. a reply that does not say merged: exit 1, nothing dispatched", rc == 1 and not f.dispatches, out)
    w = world()
    w["dispatch_status"] = {"verify-main.yml": 204, "status.yml": 500, "triage.yml": 204}
    rc, f, out = run(w)
    check("5. a failed dispatch: exit 1, loudly, after trying all three", rc == 1 and f.dispatches == DISPATCHED
          and "::error::" in out and "status.yml" in out, out)
    w = world()
    w["dispatch_status"] = PM.ApiError("POST dispatches: timeout")
    rc, f, out = run(w)
    check("5. dispatches that raise: exit 1", rc == 1 and "::error::" in out, out)
    w = world()
    w["dispatch_status"] = {"verify-main.yml": 204, "status.yml": 204, "triage.yml": 500}
    rc, f, out = run(w)
    check("5. a failed triage dispatch: exit 1, and the failure names triage and how to start it",
          rc == 1 and f.dispatches == DISPATCHED and "dispatch triage.yml: FAILED (500)" in out
          and f"::error::merged #{PR}, but dispatching triage.yml failed: start it by hand (triage: pr {PR}, event merged)" in out,
          out)


# ------------------------------------------------------------------ 6. the hourly look at proofs waiting on the cap

SCHED = {"EVENT_NAME": "schedule", "RUN_ID": "", "RUN_HEAD_SHA": "", "INPUT_PR": ""}


def test_schedule():
    rc, f, out = run(env=SCHED)
    check("6. schedule, the cap allows: the open proof is decided as a dispatch for its number would be, and merged once",
          rc == 0 and merged(f) and "considering, oldest first: #10, #4242\n" in out, out[-700:])
    w = world()
    w["other_files"][10] = [{"filename": "QPCP/Proofs/S001.lean", "status": "added"}]
    rc, f, out = run(w, SCHED)
    order = [g for g in f.gets if re.fullmatch(r"/pulls/(10|4242)", g)]
    check("6. oldest first: #10 is decided (and refused) before #4242, which is then merged",
          rc == 0 and merged(f) and "#10, #4242" in out and order and order[0] == "/pulls/10", (order, out[-500:]))
    w = world()
    w["closed"] = [{"number": 7, "merged_at": "2026-12-27T08:43:16Z", "updated_at": "2026-12-27T08:43:16Z"}]
    w["merged_by"] = {7: PM.BOT}
    rc, f, out = run(w, SCHED)
    check("6. schedule, the cap is reached: nothing is merged, and no open pull request is even listed",
          rc == 0 and not f.merges and not f.dispatches and "daily cap is reached (1 of 1" in out
          and not any(g.startswith("/pulls?state=open") for g in f.gets), out[-500:])
    w = world()
    w["open"][0]["draft"] = True
    rc, f, out = run(w, SCHED)
    check("6. a draft is not a candidate", rc == 0 and not f.merges and "considering, oldest first: #10\n" in out, out[-400:])
    w = world()
    w["open"][0]["base"] = {"ref": "dev"}
    rc, f, out = run(w, SCHED)
    check("6. a pull request into another branch is not a candidate",
          rc == 0 and not f.merges and "considering, oldest first: #10\n" in out, out[-400:])
    w = world()
    w["pr_files"] = [{"filename": "QPCP/Refutations/S777.lean", "status": "added", "sha": BLOB}]
    rc, f, out = run(w, SCHED)
    check("6. a pull request that is not one added proof file is not a candidate",
          rc == 0 and not f.merges and "considering, oldest first: #10\n" in out, out[-400:])
    w = world()
    w["issue"]["labels"].append({"name": "disputed"})
    rc, f, out = run(w, SCHED)
    check("6. a candidate refused by any rule is not merged; the run says why",
          rc == 0 and not f.merges and not f.dispatches and "disputed or retired" in out and "no candidate passed" in out, out[-400:])
    w = world()
    for i in range(PM.SWEEP_MAX + 3):
        w["open"].insert(0, {"number": 20 + i, "head": {"sha": "5" * 40}, "base": {"ref": "main"}, "draft": False})
        w["other_files"][20 + i] = [{"filename": f"QPCP/Proofs/S{100 + i}.lean", "status": "added"}]
    rc, f, out = run(w, SCHED)
    decided = sorted({int(g.rsplit("/", 1)[1]) for g in f.gets if re.fullmatch(r"/pulls/\d+", g)}
                     & set(range(20, 20 + PM.SWEEP_MAX + 3)))
    check(f"6. at most SWEEP_MAX ({PM.SWEEP_MAX}) candidates are decided per run, the oldest",
          rc == 0 and not f.merges and decided == list(range(20, 20 + PM.SWEEP_MAX - 1)) and "/pulls/10" in f.gets
          and f"considering, oldest first: #10, #20, #21, #22, #23\n" in out, (decided, out[-300:]))
    rc, f, out = run(env=dict(SCHED, PROOF_MERGE="off"))
    check("6. schedule with the switch off: nothing read, nothing written",
          rc == 0 and not f.merges and not f.gets and "switch is off" in out, out)
    rc, f, out = run(env=SCHED, cmd="plan")
    check("6. schedule, plan: says it would merge, writes nothing",
          rc == 0 and not f.merges and not f.dispatches and "plan: would merge #4242" in out, out)
    real_evaluate = PM.evaluate
    PM.evaluate = lambda api, env, now: {"merge": True, "pr": int(env["INPUT_PR"]), "head": H, "reasons": []}
    try:
        rc, f, out = run(env=dict(SCHED, PROOF_MERGE_CAP="5"))
    finally:
        PM.evaluate = real_evaluate
    check("6. two candidates that both pass (cap 5): the oldest is merged, and the run stops there",
          rc == 0 and f.merges == [(10, H)] and f.dispatches == DISPATCHED
          and f.inputs[-1] == {"pr": "10", "event": "merged"} and "#4242" not in out.split("considering", 1)[1].split("\n", 1)[1],
          (f.merges, out[-500:]))
    w = world()
    w["other_files"][10] = PM.ApiError("GET /pulls/10/files: HTTP 502")
    rc, f, out = run(w, SCHED)
    check("6. schedule, a read failed while listing candidates: nothing done", rc == 0 and not f.merges and "a read failed" in out, out[-300:])


# ------------------------------------------------------------------ 7. main is not red (h); the check is recent (i)

DISPATCH_ENV = {"EVENT_NAME": "workflow_dispatch", "INPUT_PR": str(PR), "RUN_ID": "", "RUN_HEAD_SHA": ""}
PATHS = (("workflow_run", None), ("dispatch", DISPATCH_ENV), ("schedule", SCHED))


def on_path(name, env, mut, want_merge, contains=""):
    w = world()
    if mut:
        mut(w)
    rc, f, out = run(w, env)
    if want_merge:
        check(f"7. {name}: merged once", rc == 0 and merged(f), out[-700:])
    else:
        check(f"7. {name}: refused, nothing written" + (f" ({contains})" if contains else ""),
              rc == 0 and not f.merges and not f.dispatches and "nothing to do" in out and contains in out, out[-700:])
    return f, out


def verify(*runs):
    return lambda w: w.update(verify_runs=list(runs))


def test_main_and_age():
    red = "a red verification means the last merge is to be reverted, or the failure explained, first"
    for pname, env in PATHS:
        on_path(f"{pname}, main green and the check fresh", env, None, True)
        for c in ("failure", "timed_out", "startup_failure"):
            on_path(f"{pname}, the newest verdict on main is {c}", env, verify(vrun(801, c), vrun(800)), False,
                    contains=f"verify-main run 801, concluded {c}, not success")
        on_path(f"{pname}, the reason says what a red verification means", env, verify(vrun(801, "failure")), False,
                contains=red)
        on_path(f"{pname}, a superseded cancelled run, then a failure, then an older success: the failure is the verdict",
                env, verify(vrun(804, None, "in_progress"), vrun(803, "cancelled"), vrun(802, "failure"), vrun(801)), False,
                contains="run 802, concluded failure")
        on_path(f"{pname}, a superseded cancelled run and a skipped one, then a success: passed over, merged",
                env, verify(vrun(804, None, "in_progress"), vrun(803, "cancelled"), vrun(802, "skipped"), vrun(801)), True)
        on_path(f"{pname}, a cancelled run whose successor was created long before its cancellation (a timeout), "
                "over an older success", env,
                verify(vrun(803, None, "queued"), vrun(802, "cancelled", updated_at=vt(983)), vrun(801)), False,
                contains="verify-main run 802 on main was cancelled without being superseded")
        on_path(f"{pname}, a verification in progress and one queued, then a success: merged (in progress is not a refusal)",
                env, verify(vrun(803, None, "queued"), vrun(802, None, "in_progress"), vrun(801)), True)
        on_path(f"{pname}, a verification in progress, then a failure: refused (the newest verdict is red)",
                env, verify(vrun(803, None, "in_progress"), vrun(802, "failure")), False, contains="run 802, concluded failure")
        on_path(f"{pname}, the list is empty", env, verify(), False, contains="no verification of main with a verdict")
        on_path(f"{pname}, the read fails", env,
                lambda w: w.update(verify_runs=PM.ApiError("GET verify-main runs: HTTP 502")), False, contains="a read failed")
        rule_i = "for a new check, the contributor pushes a commit, or a maintainer closes and reopens the pull request"
        on_path(f"{pname}, a check created 30 days ago", env, lambda w: w["runs"][0].update(created_at="2026-11-27T12:00:00Z"),
                False, contains=rule_i)
    # h: the rest of its edges
    refused("h. only superseded cancelled runs and skipped runs: no verdict",
            verify(vrun(803, None, "in_progress"), vrun(802, "cancelled"), vrun(801, "skipped")),
            contains="no verification of main with a verdict")
    nosup = "was cancelled without being superseded"
    refused("h. the newest run in the listing is cancelled (no successor)", verify(vrun(802, "cancelled"), vrun(801)),
            contains="verify-main run 802 on main " + nosup)
    refused("h. the refusal for a cancelled run says how to clear it", verify(vrun(802, "cancelled"), vrun(801)),
            contains="start verify-main on main by hand")
    passes("h. superseded 2 seconds after the successor's creation (as seen on this repository)",
           verify(vrun(803, None, "in_progress"), vrun(802, "cancelled", updated_at=vt(803, 2)), vrun(801)))
    passes("h. superseded with the successor created exactly 10 seconds after the cancellation",
           verify(vrun(803, None, "in_progress", created_at=vt(803)), vrun(802, "cancelled", updated_at=vt(803, -10)), vrun(801)))
    refused("h. the successor created 11 seconds after the cancellation",
            verify(vrun(803, None, "in_progress"), vrun(802, "cancelled", updated_at=vt(803, -11)), vrun(801)), contains=nosup)
    refused("h. the successor created 11 seconds before the cancellation",
            verify(vrun(803, None, "in_progress"), vrun(802, "cancelled", updated_at=vt(803, 11)), vrun(801)), contains=nosup)
    refused("h. a run cancelled by hand an hour after its successor queued",
            verify(vrun(803, None, "in_progress"), vrun(802, "cancelled", updated_at=vt(863)), vrun(801)), contains=nosup)
    for name, mut in (("the cancelled run's updated_at missing", lambda r, n: r.pop("updated_at")),
                      ("the cancelled run's updated_at malformed", lambda r, n: r.update(updated_at="soon")),
                      ("the successor's created_at missing", lambda r, n: n.pop("created_at")),
                      ("the successor's created_at malformed", lambda r, n: n.update(created_at="2026-12-27"))):
        def m(w, mut=mut):
            c, n = vrun(802, "cancelled"), vrun(803, None, "in_progress")
            mut(c, n)
            w.update(verify_runs=[n, c, vrun(801)])
        refused(f"h. {name}", m, contains=nosup)
    # The superseded test reads the immediate successor by id only, never any later run: here 804 was created
    # a second after 802's cancellation, but 803, the next run by id, was created long before it.
    refused("h. superseded is decided by the immediate successor by id, not by a later run that fits the window",
            verify(vrun(804, None, "queued", created_at=vt(850)), vrun(803, None, "queued", created_at=vt(803)),
                   vrun(802, "cancelled", updated_at=vt(850, -1)), vrun(801)), contains="verify-main run 802 on main " + nosup)
    refused("h. the same, listed out of order (sorted by id before the successor is taken)",
            verify(vrun(801), vrun(804, None, "queued", created_at=vt(850)), vrun(802, "cancelled", updated_at=vt(850, -1)),
                   vrun(803, None, "queued", created_at=vt(803))), contains="verify-main run 802 on main " + nosup)
    passes("h. the same without 803: 804 is then the immediate successor, created within the window",
           verify(vrun(804, None, "queued", created_at=vt(850)), vrun(802, "cancelled", updated_at=vt(850, -1)), vrun(801)))
    # A sharded verify-main run with one shard at its time limit concludes `cancelled` (as a `check` run with one
    # job at its limit did, 52931234316), long after the run waiting behind it was created: not superseded.
    refused("h. a run with one timed-out shard (run conclusion cancelled) over an older success",
            verify(vrun(803, None, "in_progress", created_at=vt(803)), vrun(802, "cancelled", updated_at=vt(900)), vrun(801)),
            contains="verify-main run 802 on main " + nosup)
    refused("h. a superseded cancelled run that was a re-run (attempt 2): the re-run guard still refuses",
            verify(vrun(803, None, "in_progress"), vrun(802, "cancelled", run_attempt=2), vrun(801)),
            contains="is a re-run without a verdict")
    refused("h. a queued re-run (attempt 2) newer than a success", verify(vrun(802, None, "queued", run_attempt=2), vrun(801)),
            contains="is a re-run without a verdict")
    refused("h. only unfinished runs: no verdict", verify(vrun(801, None, "in_progress")), contains="no verification of main with a verdict")
    refused("h. a newer run is a re-run in progress (its earlier verdict is hidden)",
            verify(vrun(802, None, "in_progress", run_attempt=2), vrun(801)), contains="is a re-run without a verdict")
    refused("h. a newer run is a re-run that was cancelled (its earlier verdict is hidden)",
            verify(vrun(802, "cancelled", run_attempt=2), vrun(801)), contains="is a re-run without a verdict")
    refused("h. a newer run is a re-run that was skipped",
            verify(vrun(802, "skipped", run_attempt=3), vrun(801)), contains="is a re-run without a verdict")
    passes("h. a re-run older than the verdict does not matter",
           verify(vrun(802), vrun(801, "cancelled", run_attempt=2)))
    passes("h. a re-run that ended green is the verdict", verify(vrun(802, "success", run_attempt=2), vrun(801, "failure")))
    refused("h. a completed run without a conclusion is a verdict, not success", verify(vrun(802, None), vrun(801)),
            contains="concluded None, not success")
    for c in ("neutral", "stale", "action_required"):
        refused(f"h. a newest conclusion {c} refuses", verify(vrun(802, c), vrun(801)), contains=f"concluded {c}")
    passes("h. the listing's order does not matter: the highest run id is the newest",
           verify(vrun(801, "failure"), vrun(802)))
    refused("h. ... and the other way round", verify(vrun(801), vrun(802, "failure")), contains="run 802")
    refused("h. a run of another workflow in the listing", verify(vrun(802, path=".github/workflows/x.yml"), vrun(801)),
            contains="not verify-main on main")
    refused("h. a run on another branch in the listing", verify(vrun(802, head_branch="dev"), vrun(801)),
            contains="not verify-main on main")
    refused("h. the listing is not a list", lambda w: w.update(verify_runs={"workflow_runs": "x"}), contains="could not be listed")
    refused("h. the listing has no runs key", lambda w: w.update(verify_runs={}), contains="could not be listed")
    refused("h. a run without an id", verify({"path": VM, "head_branch": "main"}), contains="not verify-main on main")
    w = world()
    rc, f, out = run(w)
    vreads = [g for g in f.gets if g.startswith("/actions/workflows/verify-main.yml/runs")]
    check("7. h costs one request per decision, for the newest 100 runs on main",
          vreads == ["/actions/workflows/verify-main.yml/runs?branch=main&exclude_pull_requests=true&per_page=100&page=1"], vreads)
    # i: the bound
    passes("i. a check created exactly 7 days before now", lambda w: w["runs"][0].update(created_at="2026-12-20T12:00:00Z"))
    refused("i. a check created 7 days and 1 second before now", lambda w: w["runs"][0].update(created_at="2026-12-20T11:59:59Z"),
            contains="more than 7 days ago")
    refused("i. a check re-run today whose run was created 8 days ago (a re-run tests the same merge commit)",
            lambda w: (w["runs"][0].update(created_at="2026-12-19T12:00:00Z", run_attempt=2,
                                           run_started_at="2026-12-27T11:00:00Z", updated_at="2026-12-27T11:30:00Z"),
                       [j.update(run_attempt=2, completed_at="2026-12-27T11:30:00Z") for j in w["jobs"]]),
            contains="more than 7 days ago")
    for bad in (None, "", "yesterday", "2026-12-27", "9999-99-99T99:99:99Z"):
        refused(f"i. a creation time of {bad!r} fails closed", lambda w, bad=bad: w["runs"][0].update(created_at=bad),
                contains="when the check run was created could not be read")
    refused("i. no creation time at all", lambda w: w["runs"][0].pop("created_at"), contains="could not be read")
    check("i. the bound is a constant of 7 days", PM.CHECK_MAX_AGE_DAYS == 7)
    # The hourly path: h is read once, after the cap, and a red main stops it before any candidate is read.
    for name, mut in (("red", verify(vrun(801, "failure"))),
                      ("unreadable", lambda w: w.update(verify_runs=PM.ApiError("GET: HTTP 502"))),
                      ("empty", verify())):
        w = world()
        mut(w)
        rc, f, out = run(w, SCHED)
        check(f"7. schedule, main {name}: nothing merged, and no open pull request or candidate is read",
              rc == 0 and not f.merges and not f.dispatches and "nothing to do" in out and "considering" not in out
              and not any(g.startswith(("/pulls?state=open", "/pulls/")) for g in f.gets)
              and f.gets[-1].startswith("/actions/workflows/verify-main.yml/runs"), (f.gets, out[-400:]))
    w = world()
    w["closed"] = [{"number": 7, "merged_at": "2026-12-27T08:43:16Z", "updated_at": "2026-12-27T08:43:16Z"}]
    w["merged_by"] = {7: PM.BOT}
    rc, f, out = run(w, SCHED)
    check("7. schedule, the cap reached: verify-main is not even read (the cap comes first)",
          rc == 0 and not f.merges and not any("verify-main" in g for g in f.gets), f.gets)
    w = world()
    w["runs"][0]["created_at"] = "2026-12-01T00:00:00Z"
    rc, f, out = run(w, SCHED)
    check("7. schedule, the oldest candidate's check is stale: refused with how to refresh it, and the run goes on",
          rc == 0 and not f.merges and "more than 7 days ago" in out and "no candidate passed" in out, out[-500:])


def main():
    print("the interim proof merger (scripts/proof_merge.py, .github/workflows/proof-merge.yml)")
    for t in (test_workflow, test_positive, test_rules, test_model, test_after, test_schedule, test_main_and_age):
        try:
            t()
        except Exception as e:
            import traceback
            traceback.print_exc()
            check(f"{t.__name__} ran to completion", False, repr(e))
    print(f"{'FAILED' if fails else 'passed'}: {fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
