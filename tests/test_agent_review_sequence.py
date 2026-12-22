#!/usr/bin/env python3
"""Agent-review pilot: the publication sequence, end to end, through the real reader, assessor and feed builder.

A temporary Git repository with real commits stands for main. Nothing is faked: `build_status.read_tree` reads the
tree and the record, `agent_review.GitView` reads Git, `agent_review.assess` judges, and `build_status.assemble`
builds the feed. Only the GitHub objects (the statement preview, the witness result, the approval and the decision
comment) are invented fixtures, as the maintainer would capture them. Accounts are invented (ids 9000001...).

The sequence (the pilot's addendum, comment 7933138869 on #160; reviewed draft in admissions/pilot-activation/ADDENDUM.md):
  1. The decision is posted on the pull request, then exactly its head is merged by hand. No record is published yet:
     the statement is pending / unclassified, counted neither as agent-reviewed nor as human-reviewed.
  2. Another build, much later, with the follow-up never published (abandoned): still pending.
  3. The later maintainer commit publishes the record and its retained evidence: agent-reviewed, only with both the
     eligible approval and the decider's separate, bound decision. Without the decision receipt: held.
  4. A wrong or missing decision binding (A10 is not A1: values are exact), or the approval offered as the decision, and a bound decision without an
     eligible retained approval: never a valid classification.
  5. A correction keeps its predecessor in the history folder; the current classification is the successor's and
     links the earlier record, labelled superseded. A suspension then stops the display and links its predecessor.
  6. A `human-reviewed` label, the merge itself and an unsupported promotion input grant no human-review status.
"""
import hashlib
import importlib.util
import io
import json
import shutil
import subprocess
import sys
import tempfile
import zipfile
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import hermetic_git  # noqa: E402

hermetic_git.isolate("qpcp-ar-sequence-")
spec = importlib.util.spec_from_file_location("build_status", ROOT / "scripts" / "build_status.py")
bs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bs)
ar = bs.agent_review
fails = 0


def check(desc, ok, detail=""):
    global fails
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'}  {desc}" + ("" if ok else f": {str(detail)[:700]}"))


sha = lambda b: hashlib.sha256(b if isinstance(b, bytes) else b.encode()).hexdigest()
T = lambda d, h="00:00:00": f"2026-12-{d:02d}T{h}Z"
NOW = datetime(2026, 12, 25)
LATER = datetime(2027, 3, 1)
SID, PR, ATTEMPT = "L900901", 4242, "A1"
POLICY = {"amendment": "https://example.invalid/pilot-amendment", "posted": T(19), "effective": T(19)}
REVIEWER, PROPOSER, DECIDER = 9000001, 9000101, 9000900
PLAIN = "Every natural number between one and three has square at most nine."
REG = {"schema": ar.REGISTRY_SCHEMA, "note": "Fixture registry for tests only. Every declaration is unverified.",
       "policy": POLICY,
       "reviewers": [{"githubId": REVIEWER, "login": "example-reviewer", "periods": [
           {"operator": "operator-a", "agent": "fixture agent", "model": "fixture model", "maintainerOperated": False,
            "effective": T(19, "01:00:00"), "revoked": None}]}],
       "proposers": [{"githubId": PROPOSER, "login": "example-proposer", "declarations": [
           {"operator": "operator-p", "maintainerOperated": False, "declared": T(19, "01:00:00"), "superseded": None}]}],
       "sharedControl": []}
LEMMA = (f"/-\nPROGRAM: gap\nPLAIN: {PLAIN}\n-/\ndef QPCP.Lemma.{SID} : Prop :=\n"
         "  ∀ (n : ℕ), 0 < n → n ≤ 3 → n * n ≤ 9\n").encode()
RENDERING = f"def QPCP.Lemma.{SID} : Prop :=\n  ∀ (n : ℕ), 0 < n → n ≤ 3 → n * n ≤ 9"


class Repo:
    """A throwaway Git repository standing for main."""

    def __init__(self):
        self.root = Path(tempfile.mkdtemp(prefix="qpcp-ar-seq-"))
        self.git("init", "-q", "-b", "main")

    def git(self, *a):
        env = {"GIT_AUTHOR_NAME": "fixture", "GIT_AUTHOR_EMAIL": "fixture@example.invalid",
               "GIT_COMMITTER_NAME": "fixture", "GIT_COMMITTER_EMAIL": "fixture@example.invalid",
               "GIT_AUTHOR_DATE": "2026-12-19T00:00:00Z", "GIT_COMMITTER_DATE": "2026-12-19T00:00:00Z",
               "PATH": "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin", "HOME": str(self.root)}
        r = subprocess.run(["git", "-C", str(self.root), "-c", "commit.gpgsign=false", *a], capture_output=True, env=env)
        if r.returncode:
            raise RuntimeError(r.stderr.decode())
        return r.stdout.decode().strip()

    def write(self, path, data):
        p = self.root / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data if isinstance(data, bytes) else data.encode())

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def blob(self, commit, path):
        return self.git("rev-parse", f"{commit}:{path}")

    def remove(self):
        shutil.rmtree(self.root, ignore_errors=True)


def base_repo():
    """main with the maintainer's inputs, a scripts tree and the registry (policy effective); then the statement's
    pull request head (one added file) and its hand merge, after the decision was posted."""
    r = Repo()
    r.write("lean-toolchain", "leanprover/lean4:v4.36.0\n")
    r.write("lake-manifest.json", json.dumps({"packages": [{"name": "mathlib", "rev": "4" * 40}]}))
    for m in ar.TRUSTED_MODULES:
        r.write(m, f"-- {m} (fixture)\n")
    r.write("scripts/fixture_checker.py", "# the checker's tree (fixture)\n")
    r.write(ar.REGISTRY, json.dumps(REG, indent=1))
    base = r.commit("base")
    r.git("checkout", "-q", "-b", "proposal")
    r.write(f"QPCP/Lemmas/{SID}.lean", LEMMA)
    head = r.commit(f"Propose {SID}")
    r.git("checkout", "-q", "main")
    r.git("merge", "-q", "--no-ff", "-m", f"Merge exactly head {head[:12]} (the decision is posted)", head)
    return r, base, head


def decision_body(base, head, blob, attempt=ATTEMPT):
    return (f"Admission decision for {SID}: admitted on the pilot route.\n\nAttempt: {attempt}\nHead: {head}\n"
            f"Statement blob: {blob}\nBase: {base}\nPolicy: {POLICY['amendment']}\n\n"
            "Assessments and the remaining window are in the review record.")


def decision_receipt(body, author=DECIDER, comment=555001, posted=T(20, "12:00:00"), pr=PR):
    return json.dumps({"id": comment, "html_url": f"https://github.com/{ar.REPOSITORY}/pull/{pr}#issuecomment-{comment}",
                       "issue_url": f"https://api.github.com/repos/{ar.REPOSITORY}/issues/{pr}",
                       "user": {"id": author, "login": "example-decider"}, "created_at": posted, "updated_at": posted,
                       "body": body}).encode()


def record_and_evidence(r, base, head, rid=f"AR-{SID}-1", supersedes=None, state="valid", reasons=None):
    """The record a later maintainer commit publishes, and its retained evidence, bound to the real commits."""
    blob = r.blob(head, f"QPCP/Lemmas/{SID}.lean")
    z = io.BytesIO()
    with zipfile.ZipFile(z, "w") as zf:
        zf.writestr("preview.json", json.dumps({"pr": PR, "head_sha": head, "ident": SID, "text": RENDERING,
                                                "complete": True, "characters": len(RENDERING)}))
    zbytes = z.getvalue()
    scripts = r.blob(base, "scripts")
    wres = json.dumps({"kind": "witness", "ident": SID, "verdict": "ACCEPTED", "reason": None, "witnessBlob": "7" * 40,
                       "witnessSha256": "8" * 64, "statementBlob": blob, "toolchain": "leanprover/lean4:v4.36.0",
                       "mathlib": "4" * 40, "scriptsTree": scripts}).encode()
    abody = "Approved: reasons, witness and search attached."
    appr = json.dumps({"id": 777, "user": {"id": REVIEWER, "login": "example-reviewer"}, "state": "APPROVED",
                       "submitted_at": T(20), "commit_id": head, "body": abody}).encode()
    dbody = decision_body(base, head, blob)
    dec = decision_receipt(dbody)
    rec = {
        "schema": ar.RECORD_SCHEMA, "id": rid, "supersedes": supersedes, "policyVersion": POLICY["amendment"],
        "registryVersion": r.blob(base, ar.REGISTRY), "registryCommit": base, "attempt": ATTEMPT, "pr": PR,
        "head": head, "base": base,
        "statement": {"id": SID, "path": f"QPCP/Lemmas/{SID}.lean", "blob": blob, "program": "gap", "plain": PLAIN},
        "inputs": {p: r.blob(base, p) for p in ar.REQUIRED_INPUTS}, "toolchain": "leanprover/lean4:v4.36.0",
        "mathlib": "4" * 40, "checker": {"scripts": scripts, "run": 123456, "attempt": 1},
        "rendering": {"textSha256": sha(RENDERING), "artifact": {"run": 123456, "id": 98765, "digest": sha(zbytes)}},
        "witness": {"verdict": "ACCEPTED", "sha256": "8" * 64, "blob": "7" * 40, "statementBlob": blob,
                    "resultSha256": sha(wres),
                    "feasibility": {"description": "n = 1 satisfies both hypotheses jointly.", "degenerate": False},
                    "substantive": {"status": "unknown", "description": "No substantive instance found by the search recorded.",
                                    "artifactSha256": None}},
        "classification": "exercise",
        "search": {"scope": "Mathlib and this repository at the base commit.", "versions": "base and Mathlib as recorded",
                   "limits": "Name and statement-shape search only; not exhaustive.", "result": "no match located",
                   "artifactSha256": "9" * 64},
        "source": {"kind": "none", "note": "Proposed directly; no manuscript source."},
        "intendedUse": "A bound used in the gap program's counting step.", "conflicts": "none declared",
        "proposer": {"githubId": PROPOSER, "login": "example-proposer"},
        "reviewer": {"githubId": REVIEWER, "login": "example-reviewer"},
        "review": {"id": 777, "submitted": T(20), "bodySha256": sha(abody), "receiptSha256": sha(appr)},
        "reasons": reasons or "The statement matches its PLAIN line and is a routine exercise.",
        "reread": {"at": T(20, "06:00:00"), "note": "Final reread of the record and its evidence before the decision."},
        "state": state, "decided": T(20, "12:00:00"),
        "admission": {"decider": {"githubId": DECIDER, "login": "example-decider"}, "authority": "maintainer",
                      "authorization": POLICY["amendment"], "conflicts": "none: the decider has no material interest",
                      "decision": {"comment": 555001,
                                   "url": f"https://github.com/{ar.REPOSITORY}/pull/{PR}#issuecomment-555001",
                                   "posted": T(20, "12:00:00"), "bodySha256": sha(dbody), "receiptSha256": sha(dec)}}}
    ev = {"statement-preview.zip": zbytes, "witness.json": wres, "approval.json": appr, "decision.json": dec}
    return rec, ev


def publish(r, rec, ev, msg="Publish the review record and its evidence (transcription of the posted decision)"):
    r.write(f"{ar.RECORD_DIR}/{SID}.json", json.dumps(rec, indent=1))
    for name, data in ev.items():
        if data is not None:
            r.write(f"{ar.EVIDENCE_DIR}/{rec['id']}/{name}", data)
    return r.commit(msg)


def issue(labels):
    return {"number": int(SID[1:]), "title": SID, "state": "closed", "labels": [{"name": x} for x in labels],
            "html_url": "https://example.invalid/issues/900901", "assignees": [], "created_at": T(18),
            "user": {"login": "example-proposer"}}


def build(r, now=NOW, labels=()):
    """The real reader and feed builder on the repository as it is now; the statement's row and the counts."""
    doc = bs.assemble(bs.read_tree(r.root), [issue(list(labels))], [], [], [], now=now, record=None, repo="o/r")
    row = next((x for x in doc["steps"] if x["id"] == SID), None)
    return row, doc["count"]


def no_credit(row, count):
    return (row is not None and row["reviewClass"] == "none" and row["reviewed"] is False
            and count["agentReviewed"]["total"] == 0 and count["humanReviewed"] == 0)


repos = []
try:
    # 1. Decision posted, exact head merged, no record published.
    print("1-2. merged with no record: pending")
    r, base, head = base_repo()
    repos.append(r)
    row, count = build(r, labels=["human-reviewed"])
    check("1. the merged statement is a contributed row", row is not None and row["origin"] == "contributed", row)
    check("1. no record yet: pending / unclassified, not shown as reviewed",
          row and row["reviewState"] == "missing" and row["reviewLabel"].startswith("Pending") and "unclassified" in row["reviewLabel"],
          row and (row["reviewState"], row["reviewLabel"]))
    check("1. the merge and a human-reviewed label count as neither agent-reviewed nor human-reviewed", no_credit(row, count),
          (row, count.get("agentReviewed"), count.get("humanReviewed")))
    # 2. The follow-up is abandoned: a much later build is still pending.
    row, count = build(r, now=LATER)
    check("2. a later build with the follow-up abandoned: still pending, no credit",
          row and row["reviewState"] == "missing" and no_credit(row, count), row and row["reviewState"])

    # 3. The later record commit.
    print("3. the record is published")
    rec, ev = record_and_evidence(r, base, head)
    r_held, b2, h2 = base_repo()
    repos.append(r_held)
    rec_h, ev_h = record_and_evidence(r_held, b2, h2)
    publish(r_held, rec_h, dict(ev_h, **{"decision.json": None}))
    row, count = build(r_held)
    check("3. the record without the decision receipt: held, no credit",
          row and row["reviewState"] == "held" and no_credit(row, count) and "pending" in " ".join(row["reviewProblems"]),
          row and (row["reviewState"], row["reviewProblems"]))
    rc1 = publish(r, rec, ev)
    row, count = build(r, labels=["human-reviewed"])
    check("3. with the eligible approval and the decider's separate bound decision: agent-reviewed",
          row and row["reviewState"] == "valid" and row["reviewClass"] == "agent-reviewed"
          and row["reviewClassification"] == "exercise" and count["agentReviewed"]["total"] == 1,
          row and (row["reviewState"], row["reviewProblems"]))
    check("3. the feed links the exact record commit, and nothing is superseded yet",
          row and row["reviewRecordCommit"] == rc1 and row["reviewSupersedes"] is None, row and row["reviewRecordCommit"])
    check("3. still no human-review status, label or not", row and row["reviewed"] is False and count["humanReviewed"] == 0,
          (row and row["reviewed"], count["humanReviewed"]))

    # 4. Wrong or missing decision binding.
    print("4. wrong decision bindings")
    def other_author(rec, ev):
        raw = decision_receipt(json.loads(ev["decision.json"])["body"], author=9000777)
        rec["admission"]["decision"]["receiptSha256"] = sha(raw)
        return rec, dict(ev, **{"decision.json": raw})

    def approval_as_decision(rec, ev):
        rec["admission"]["decision"]["receiptSha256"] = sha(ev["approval.json"])
        return rec, dict(ev, **{"decision.json": ev["approval.json"]})

    def other_head(rec, ev):
        body = decision_body(rec["base"], "c" * 40, rec["statement"]["blob"])
        raw = decision_receipt(body)
        rec["admission"]["decision"].update(bodySha256=sha(body), receiptSha256=sha(raw))
        return rec, dict(ev, **{"decision.json": raw})

    def attempt_a10(rec, ev):
        body = decision_body(rec["base"], rec["head"], rec["statement"]["blob"], attempt=rec["attempt"] + "0")
        raw = decision_receipt(body)
        rec["admission"]["decision"].update(bodySha256=sha(body), receiptSha256=sha(raw))
        return rec, dict(ev, **{"decision.json": raw})

    for desc, change in (("a decision posted by another account", other_author),
                         ("a decision bound to attempt A10 for a record of attempt A1 (exact values, no prefix match)",
                          attempt_a10),
                         ("the approval offered as the decision", approval_as_decision),
                         ("a decision naming another head", other_head)):
        rw, bw, hw = base_repo()
        repos.append(rw)
        recw, evw = change(*record_and_evidence(rw, bw, hw))
        publish(rw, recw, evw)
        row, count = build(rw)
        check(f"4. {desc}: invalid, no valid classification, no credit",
              row and row["reviewState"] == "invalid" and no_credit(row, count), row and (row["reviewState"], row["reviewProblems"]))

    # 4. The decision is present and bound, but the approval is not eligible, or not retained.
    for desc, change in (("an approval from an account not in the registry",
                          lambda rec, ev: ({**rec, "reviewer": {"githubId": 9000444, "login": "example-unregistered"},
                                            "review": {**rec["review"], "receiptSha256": sha(json.dumps({**json.loads(ev["approval.json"]), "user": {"id": 9000444, "login": "example-unregistered"}}).encode())}},
                                           dict(ev, **{"approval.json": json.dumps({**json.loads(ev["approval.json"]), "user": {"id": 9000444, "login": "example-unregistered"}}).encode()}))),
                         ("no retained approval", lambda rec, ev: (rec, dict(ev, **{"approval.json": None})))):
        rw, bw, hw = base_repo()
        repos.append(rw)
        recw, evw = change(*record_and_evidence(rw, bw, hw))
        publish(rw, recw, evw)
        row, count = build(rw)
        check(f"4. the bound decision with {desc}: no valid classification, no credit",
              row and row["reviewState"] in ("invalid", "held") and no_credit(row, count),
              row and (row["reviewState"], row["reviewProblems"]))

    # 5. A correction keeps its predecessor; then a suspension.
    print("5. correction and suspension")
    pred = (r.root / ar.RECORD_DIR / f"{SID}.json").read_bytes()
    r.write(f"{ar.HISTORY_DIR}/AR-{SID}-1.json", pred)
    rec2, ev2 = record_and_evidence(r, base, head, rid=f"AR-{SID}-2", supersedes={"id": f"AR-{SID}-1", "blob": ar.blob_id(pred)},
                                    reasons="Corrected reasons: the statement matches its PLAIN line; a routine exercise.")
    rc2 = publish(r, rec2, ev2, msg="Correct the record by a new version; keep the predecessor")
    row, count = build(r)
    check("5. the correction is current and valid; its record commit is the correction's",
          row and row["reviewState"] == "valid" and row["reviewRecordCommit"] == rc2 and count["agentReviewed"]["total"] == 1,
          row and (row["reviewState"], row["reviewProblems"]))
    sup = (row or {}).get("reviewSupersedes") or {}
    check("5. the current classification links the earlier record, labelled superseded and kept",
          sup.get("id") == f"AR-{SID}-1" and sup.get("path") == f"{ar.HISTORY_DIR}/AR-{SID}-1.json"
          and "superseded" in sup.get("label", "") and (r.root / sup["path"]).read_bytes() == pred, sup)
    check("5. the predecessor's bytes are kept unchanged in the history folder (append-only)",
          r.git("log", "--format=%H", "--", f"{ar.HISTORY_DIR}/AR-{SID}-1.json").count("\n") == 0)
    pred2 = (r.root / ar.RECORD_DIR / f"{SID}.json").read_bytes()
    r.write(f"{ar.HISTORY_DIR}/AR-{SID}-2.json", pred2)
    rec3, ev3 = record_and_evidence(r, base, head, rid=f"AR-{SID}-3", state="suspended",
                                    supersedes={"id": f"AR-{SID}-2", "blob": ar.blob_id(pred2)})
    publish(r, rec3, ev3, msg="Suspend reliance by a new record version; keep the predecessor")
    row, count = build(r)
    check("5. a suspension: not shown as reviewed, no credit, and it links the suspended version",
          row and row["reviewState"] == "suspended" and no_credit(row, count)
          and (row.get("reviewSupersedes") or {}).get("id") == f"AR-{SID}-2", row and (row["reviewState"], row.get("reviewSupersedes")))
    check("5. both predecessors are still kept", all((r.root / ar.HISTORY_DIR / f"AR-{SID}-{k}.json").is_file() for k in (1, 2)))

    # 6. Unsupported promotion input grants nothing.
    print("6. no promotion in this pilot")
    rp, bp, hp = base_repo()
    repos.append(rp)
    recp, evp = record_and_evidence(rp, bp, hp)
    publish(rp, recp, evp)
    rp.write(f"{ar.RECORD_DIR}/promotion/{SID}.json", json.dumps({"promote": "human-reviewed", "by": 9000555}))
    rp.commit("An unsupported promotion input")
    row, count = build(rp, labels=["human-reviewed", "promoted"])
    check("6. a promotion file and labels change nothing: agent-reviewed only, no human-review status",
          row and row["reviewClass"] == "agent-reviewed" and row["reviewed"] is False and count["humanReviewed"] == 0,
          row and (row["reviewClass"], row["reviewed"], count["humanReviewed"]))
    recx = dict(recp, promotion={"class": "human-reviewed", "reviewer": 9000555})
    publish(rp, recx, evp, msg="A record carrying a promotion field")
    row, count = build(rp, labels=["human-reviewed"])
    check("6. a record carrying a promotion field is refused (schema), so it gives no classification at all",
          row and row["reviewState"] == "invalid" and no_credit(row, count), row and (row["reviewState"], row["reviewProblems"]))
finally:
    for x in repos:
        x.remove()

print(f"{'FAILED' if fails else 'passed'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
