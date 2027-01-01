#!/usr/bin/env python3
"""The site reports verified results only (#113, #114, #133). No network.

    python3 -I tests/test_verification_record.py

Synthetic Git repositories, records and GitHub data; a local bare repository
stands in for the site-data branch. The browser fallback runs the real
docs/assets/site.js under node (CI) or `osascript -l JavaScript` (macOS);
with neither it FAILS, it does not skip.

  1. A new proof file on main while verification is pending: the counts stay
     at the last verified numbers and the new step is "pending".
  2. A failed verification run: no record is built, and the last verified
     record stays the published one and the one the site shows.
  3. A step issue closed as "not planned" with no proof is never "proved",
     with the feed (build_status) and without it (site.js fallback).
  4. An existing record is never overwritten: an identical second run is a
     no-op, a different verdict or digest is a fault; latest.json moves only
     forward along main's history; a commit not on main gets no record.
  5. Every step belongs to a displayed program, and the program counts sum to
     the totals.
  6. The record builder refuses partial runs, missing shards, a missing or
     extra contribution, a blob that is not the file on main, and any verdict
     other than ACCEPTED.
  8. A proof the record lists whose file has since been deleted from main is
     not proved: the counts, overall and per program, drop by one, the step
     keeps "was verified at <commit>" for its page only, and the browser's
     guard takes any verdict without a verified file out of the counts.
  9. Publication: fetch-latest names the site-data commit that added each
     record and the first record that accepted each exact file; the feed's
     citation link is pinned to that commit.
 10. S059's page data, built from the real tree: the definition its one-line
     statement names (source and lines), the pinned citation, and the
     reproduce command with its expected output.
  7. The workflows: the verify job is read-only; only the publish job can
     write, it needs the verify job, is limited to main and runs no Lean; the
     status workflow no longer re-creates or force-pushes site-data. The
     shards: the same N in verify-main's matrix, publish's --shards, check's
     record matrix and its coverage job; no status condition on publish or on
     the coverage job; `check` requires both record jobs on the maintainer
     route; no step in check's pull request job has a limit below the job's.
 11. Shards: four shards build the same record as one run; a gap, an
     overlap, a wrong commit, shards from two commits, a checkout whose
     tracked files changed (any tracked file, the ones the record path reads
     named), a missing, failed or extra shard, another N or another
     assignment each publish nothing; the assignment is deterministic, and
     adding one contribution moves no other; a shard fails when a module it
     imports from another shard is rejected (the real record command with a
     stand-in verifier), though it lists only its own.
"""

import contextlib
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import hermetic_git  # noqa: E402

# Before any fixture: no inherited GIT_* variable, no system or global config, a private HOME,
# and every temporary folder under one private root with a Git ceiling (tests/hermetic_git.py).
hermetic_git.isolate()
fails = 0
GIT_ID = ["-c", "user.name=qpcp-test", "-c", "user.email=qpcp-test@example.invalid", "-c", "commit.gpgsign=false"]


def check(desc, okay, detail=""):
    global fails
    fails += not okay
    print(f"  {'ok  ' if okay else 'FAIL'}  {desc}" + ("" if okay else f": {str(detail)[:400]}"))


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


bs, vr, sd = load("build_status"), load("verification_record"), load("site_data")


def git(cwd, *args):
    r = subprocess.run(["git", *GIT_ID, *args], cwd=cwd, capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr}")
    return r.stdout.strip()


def blob_of(data):
    import hashlib
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


# ------------------------------------------------------------ synthetic data

STATEMENTS = "namespace QPCP.Statement\n\n/-- One. -/\ndef S001 : Prop := True\n\n/-- Two. -/\ndef S002 : Prop := True\n\nend QPCP.Statement\n"
PROOF = "import QPCP.Statements\n\nnamespace QPCP.Proof\n\ntheorem {i} : QPCP.Statement.{i} := trivial\n\nend QPCP.Proof\n"
MATHLIB = "a" * 40


def make_main(base):
    """A repository with S001 proved; returns (path, commit)."""
    repo = base / "main"
    (repo / "QPCP" / "Proofs").mkdir(parents=True)
    (repo / "QPCP" / "Statements.lean").write_text(STATEMENTS)
    (repo / "QPCP" / "Proofs" / "S001.lean").write_text(PROOF.format(i="S001"))
    # Not contributions: as on main.
    (repo / "QPCP" / "Proofs" / "README.md").write_text("Proofs go here.\n")
    (repo / "QPCP" / "Lemmas").mkdir(parents=True)
    (repo / "QPCP" / "Lemmas" / ".gitkeep").write_text("")
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (repo / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": MATHLIB}]}))
    git(repo, "init", "-q", "-b", "main")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "c1")
    return repo, git(repo, "rev-parse", "HEAD")


def evidence_for(repo, sha, verdict="ACCEPTED", digest="d" * 64, **mode):
    items = []
    for line in git(repo, "ls-tree", "-r", sha, "--", "QPCP/Proofs").splitlines():
        meta, path = line.split("\t", 1)
        if not path.endswith(".lean"):
            continue
        ident = Path(path).stem
        items.append({"kind": "proof", "id": ident, "declaration": f"QPCP.Proof.{ident}", "path": path,
                      "blob": meta.split()[2], "verdict": verdict, "statementDigest": digest,
                      "dependsOn": ["QPCP.Config"]})
    doc = {"format": vr.EVIDENCE_FORMAT, "only": None, "shard": [1, 1], "replayOnly": False,
           "commit": sha, "inputs": vr.tree_inputs(repo, sha), "assignment": vr.ASSIGNMENT, "items": items}
    doc.update(mode)
    return doc


def shard_docs(repo, sha, n, **kw):
    """The evidence of n shards of one run: each lists exactly the items the assignment gives it."""
    whole = evidence_for(repo, sha, **kw)
    return [dict(whole, shard=[k, n], items=[i for i in whole["items"] if vr.shard_of(i["id"], n) == k])
            for k in range(1, n + 1)]


def record_for(repo, sha, url="https://github.com/o/r/actions/runs/1/attempts/1", **kw):
    return vr.build_record([evidence_for(repo, sha, **kw)], repo, sha, url, 1)


def steps_json(*ids):
    return [{"id": i, "title": f"Step {i}", "section": "S", "difficulty": 1, "deps": [], "program": "foundations"}
            for i in ids]


def tree_with(proofs, commit="c" * 40, steps=None):
    return {"steps": steps or steps_json("S001", "S002", "S003"),
            "programs": [{"id": "foundations", "title": "Foundations", "open": True}],
            "retired": set(), "barriers": [], "lemmas": [], "proofs": proofs, "refutations": {}, "commit": commit}


def issue(n, ident, state="open", reason=None, labels=("step",)):
    return {"number": n, "title": f"{ident}: x", "state": state, "state_reason": reason,
            "labels": [{"name": l} for l in labels], "html_url": f"https://example.invalid/issues/{n}",
            "assignees": []}


def status(tree, record, issues=()):
    return bs.assemble(tree, list(issues), [], [], [], record=record)


def by_id(doc):
    return {s["id"]: s for s in doc["steps"]}


# ------------------------------------------------------------ the browser fallback

def run_js(expr):
    """Evaluate site.js and then `expr` (which yields a JSON string); returns the parsed value."""
    site = (ROOT / "docs" / "assets" / "site.js").read_text()
    node = shutil.which("node")
    if node:
        r = subprocess.run([node, "-e", "var window = {};\n" + site + "\nconsole.log(" + expr + ");"],
                           capture_output=True, text=True, timeout=60)
    elif shutil.which("osascript"):
        r = subprocess.run(["osascript", "-l", "JavaScript", "-e", "var window = {};\n" + site + "\n" + expr + ";"],
                           capture_output=True, text=True, timeout=60)
    else:
        raise RuntimeError("no JavaScript runtime (node or osascript): the fallback test cannot run")
    if r.returncode:
        raise RuntimeError(r.stderr[-400:])
    return json.loads(r.stdout.strip())


def main():
    base = Path(tempfile.mkdtemp(prefix="qpcp-records-"))
    try:
        repo, c1 = make_main(base)
        rec1 = record_for(repo, c1)
        b1 = rec1["evidence"]["items"][0]["blob"]
        check("the record for a fully accepted run is built from the tree at its commit",
              rec1["evidence"]["commit"] == c1 and rec1["evidence"]["mathlib"] == MATHLIB
              and rec1["evidence"]["items"][0]["statementLine"] == 4)

        # 1. A new proof on main, not yet verified.
        tree = tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": b1},
                          "S002": {"path": "QPCP/Proofs/S002.lean", "blob": blob_of(b"new")}}, commit="f" * 40)
        doc = status(tree, rec1)
        steps = by_id(doc)
        check("1. counts stay at the last verified numbers (1 proved)", doc["count"]["proved"] == 1, doc["count"])
        check("1. the new proof is pending verification, not proved",
              steps["S002"]["status"] == "pending" and doc["count"]["pending"] == 1, steps["S002"])
        check("1. the verified step names its commit and run",
              steps["S001"]["verified"]["commit"] == c1 and steps["S001"]["verified"]["runUrl"].endswith("/attempts/1"))
        check("1. the feed says the newest commit is not verified",
              doc["verification"]["commit"] == c1 and doc["verification"]["current"] is False)
        tampered = tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": blob_of(b"changed")}})
        check("1. a file whose bytes differ from the verified blob is pending, not proved",
              by_id(status(tampered, rec1))["S001"]["status"] == "pending")

        # 8. The same record, after S001's file was deleted from main.
        kept = status(tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": b1}}), rec1)
        gone = status(tree_with({}), rec1)
        s1 = by_id(gone)["S001"]
        check("8. a deleted proof is not proved, though the record lists it",
              s1["status"] == "open" and s1["verified"] is None, s1)
        check("8. the overall count drops by one when the file is deleted",
              kept["count"]["proved"] == 1 and gone["count"]["proved"] == 0, (kept["count"], gone["count"]))
        check("8. the program's count drops by one too",
              kept["programs"][0]["count"]["proved"] == 1 and gone["programs"][0]["count"]["proved"] == 0,
              (kept["programs"][0]["count"], gone["programs"][0]["count"]))
        check("8. the step keeps 'was verified at <commit>' for its page, and nothing else",
              s1["formerlyVerified"] == {"status": "proved", "commit": c1, "path": "QPCP/Proofs/S001.lean", "blob": b1,
                                         "record": f"records/{c1}.json", "recordUrl": ""}
              and by_id(kept)["S001"]["formerlyVerified"] is None, s1["formerlyVerified"])
        check("8. no credit is given for the deleted proof", gone["people"] == {}, gone["people"])
        ok = run_js("JSON.stringify(window.QPCP._enforceVerified(" + json.dumps(gone) + ").count)")
        check("8. browser: the guard leaves a consistent feed's counts alone", ok == gone["count"], ok)
        forged = json.loads(json.dumps(kept))
        forged["steps"][0]["verified"] = None  # "proved", but no verified file named
        js = run_js("JSON.stringify((function () { var d = window.QPCP._enforceVerified(" + json.dumps(forged) + ");"
                    " return { s: d.steps[0].status, n: d.count.proved, p: d.programs[0].count.proved }; })())")
        check("8. browser: a verdict without a verified file is shown as unknown and leaves both counts",
              js == {"s": "unknown", "n": 0, "p": 0}, js)

        # 1c (#155 review): the overall count, the program counts and each person's lists always agree.
        agree = ("(function (d) { var proved = d.steps.filter(function (x) { return x.status === 'proved'; }).map(function (x) { return x.id; }).sort();"
                 " var refuted = d.steps.filter(function (x) { return x.status === 'refuted'; }).map(function (x) { return x.id; }).sort();"
                 " var people = { proved: [], refuted: [] }; Object.keys(d.people).forEach(function (w) {"
                 "   people.proved = people.proved.concat(d.people[w].proved); people.refuted = people.refuted.concat(d.people[w].refuted); });"
                 " var prog = { proved: 0, refuted: 0 }; d.programs.forEach(function (p) { prog.proved += p.count.proved || 0; prog.refuted += p.count.refuted || 0; });"
                 " return { proved: proved, refuted: refuted, peopleProved: people.proved.sort(), peopleRefuted: people.refuted.sort(),"
                 "   count: [d.count.proved, d.count.refuted], prog: [prog.proved, prog.refuted] }; })")
        two = status(tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": b1}}), rec1)
        two["steps"][0]["who"] = "alice"
        two["people"] = {"alice": {"proved": ["S001"], "refuted": [], "stated": []}}
        cases = {"a consistent feed": kept, "the deletion's feed": gone, "a forged verdict": forged, "a forged credited verdict": two}
        two_forged = json.loads(json.dumps(two))
        two_forged["steps"][0]["verified"] = None
        cases["a forged credited verdict, unverified"] = two_forged
        for desc, feed in cases.items():
            r = run_js("JSON.stringify(" + agree + "(window.QPCP._enforceVerified(" + json.dumps(feed) + ")))")
            credited = [x["id"] for x in feed["steps"] if x.get("who")]
            check(f"1c. browser, {desc}: counts, program counts and people's lists agree",
                  r["count"] == [len(r["proved"]), len(r["refuted"])] == r["prog"]
                  and r["peopleProved"] == [i for i in r["proved"] if i in credited]
                  and r["peopleRefuted"] == [i for i in r["refuted"] if i in credited], r)

        # Site-data stand-in: a bare repository, and main's history for ancestry.
        remote = base / "site-data.git"
        git(base, "init", "-q", "--bare", str(remote))
        git(repo, "update-ref", "refs/remotes/origin/main", c1)
        is_anc = sd.ancestry(repo)

        def publish(record):
            return sd.write_with_retry(str(remote), lambda d: sd.apply_record(d, record, is_anc, sd.positions(repo)), "test")

        def remote_file(path):
            r = subprocess.run(["git", "--git-dir", str(remote), "show", f"site-data:{path}"],
                               capture_output=True, text=True)
            return r.stdout if r.returncode == 0 else None

        check("4. the first record is published", publish(rec1) is True)
        latest = json.loads(remote_file("latest.json"))
        check("4. latest.json points at it", latest["commit"] == c1 and latest["record"] == f"records/{c1}.json")

        # 2. A failed run on a later commit.
        (repo / "QPCP" / "Proofs" / "S002.lean").write_text(PROOF.format(i="S002"))
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "c2")
        c2 = git(repo, "rev-parse", "HEAD")
        git(repo, "update-ref", "refs/remotes/origin/main", c2)
        try:
            record_for(repo, c2, verdict="REJECTED")
            check("2. a run that rejected something yields no record", False, "built")
        except vr.Fault as e:
            check(f"2. a run that rejected something yields no record ({e})", "REJECTED" in str(e))
        check("2. the last verified record stays published", json.loads(remote_file("latest.json"))["commit"] == c1)
        out = base / "fetched.json"
        sd.cmd_fetch_latest(str(remote), str(out))
        fetched = json.loads(out.read_text())
        doc = status(tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": b1},
                                "S002": {"path": "QPCP/Proofs/S002.lean", "blob": blob_of(PROOF.format(i="S002").encode())}},
                               commit=c2), fetched)
        check("2. the site keeps showing the last verified record, with its commit and date",
              doc["verification"]["commit"] == c1 and doc["verification"]["verifiedAt"] == rec1["verifiedAt"]
              and doc["count"]["proved"] == 1 and by_id(doc)["S002"]["status"] == "pending")

        # 4. Immutability, and latest.json only moving forward.
        again = record_for(repo, c1, url="https://github.com/o/r/actions/runs/2/attempts/1")
        before = remote_file(f"records/{c1}.json")
        check("4. a second run with identical evidence changes nothing", publish(again) is False
              and remote_file(f"records/{c1}.json") == before)
        for desc, rec in (("verdict-relevant digest", record_for(repo, c1, digest="e" * 64)),):
            try:
                publish(rec)
                check(f"4. a second run with a different {desc} is a fault", False, "published")
            except sd.Fault as e:
                check(f"4. a second run with a different {desc} is a fault ({str(e)[:60]}...)", "never overwritten" in str(e))
        changed = json.loads(json.dumps(rec1))
        changed["evidence"]["items"][0]["verdict"] = "REJECTED"
        try:
            publish(changed)
            check("4. a second run with a different verdict is a fault", False, "published")
        except sd.Fault:
            check("4. a second run with a different verdict is a fault", True)
        check("4. the existing record is unchanged", remote_file(f"records/{c1}.json") == before)
        rec2 = record_for(repo, c2)
        publish(rec2)
        check("4. latest.json moves to a descendant", json.loads(remote_file("latest.json"))["commit"] == c2)
        publish(again)
        check("4. publishing an older commit's record does not move latest.json back",
              json.loads(remote_file("latest.json"))["commit"] == c2)
        log = subprocess.run(["git", "--git-dir", str(remote), "log", "--oneline", "site-data"],
                             capture_output=True, text=True).stdout.splitlines()
        check(f"4. site-data keeps its history ({len(log)} commits)", len(log) == 2, log)

        # 9. Publication data, from site-data's own history.
        def added_in(path):
            return subprocess.run(["git", "--git-dir", str(remote), "log", "--diff-filter=A", "--format=%H",
                                   "site-data", "--", path], capture_output=True, text=True).stdout.strip()
        sd.cmd_fetch_latest(str(remote), str(out))
        fetched = json.loads(out.read_text())
        pub = fetched["publication"]
        check("9. fetch-latest names the site-data commit that added the latest record",
              pub["recordCommit"] == added_in(f"records/{c2}.json") != "", pub["recordCommit"])
        e1 = pub["index"]["entries"][f"proof:S001:{b1}"]
        check("9. S001's file is unchanged since c1: verified at c1 and c2, first c1, last c2",
              [v["commit"] for v in e1["verified"]] == [c1, c2] and e1["first"]["commit"] == c1 and e1["last"]["commit"] == c2, e1)
        check("9. fetch-latest names the site-data commit that added each record",
              pub["recordCommits"][f"records/{c1}.json"] == added_in(f"records/{c1}.json"), pub["recordCommits"])
        check("9. S002 first verified at c2",
              pub["index"]["entries"][f"proof:S002:{blob_of(PROOF.format(i='S002').encode())}"]["first"]["commit"] == c2)
        check("9. the record's own bytes are unchanged by fetching", "publication" not in json.loads(remote_file(f"records/{c2}.json")))
        b2 = blob_of(PROOF.format(i="S002").encode())
        doc = bs.assemble(tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": b1},
                                     "S002": {"path": "QPCP/Proofs/S002.lean", "blob": b2}}, commit=c2),
                          [], [], [], [], record=fetched, repo="o/r")
        v1 = by_id(doc)["S001"]["verified"]
        check("9. the citation link is pinned to the site-data commit that published the record",
              v1["citeUrl"] == f"https://raw.githubusercontent.com/o/r/{pub['recordCommit']}/records/{c2}.json", v1["citeUrl"])
        check("9. the page's first verification is c1, with its own pinned record",
              v1["firstVerified"]["commit"] == c1 and v1["firstVerified"]["recordUrl"]
              == f"https://raw.githubusercontent.com/o/r/{added_in(f'records/{c1}.json')}/records/{c1}.json", v1["firstVerified"])
        git(repo, "checkout", "-q", "-b", "side", c1)
        (repo / "x.txt").write_text("x")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "side")
        side = git(repo, "rev-parse", "HEAD")
        side_rec = record_for(repo, side)
        (base / "side.json").write_text(json.dumps(side_rec))
        try:
            sd.cmd_publish_record(str(base / "side.json"), str(remote), str(repo))
            check("4. a commit that is not on main gets no record", False, "published")
        except sd.Fault as e:
            check("4. a commit that is not on main gets no record", "not on main" in str(e), e)
        check("4. ...and nothing was written for it", remote_file(f"records/{side}.json") is None)
        git(repo, "checkout", "-q", "main")

        # 3. A step issue closed as not planned, with no proof.
        closed = [issue(3, "S003", state="closed", reason="not_planned")]
        for desc, rec in (("with the feed and a record", rec1), ("with the feed and no record", None)):
            s3 = by_id(status(tree_with({"S001": {"path": "QPCP/Proofs/S001.lean", "blob": b1}}), rec, closed))["S003"]
            check(f"3. a closed, not-planned issue is not proved ({desc}): {s3['status']}", s3["status"] != "proved")
        js = run_js("JSON.stringify((function () { var d = window.QPCP._buildFromApi(" + json.dumps(steps_json("S001", "S003")) +
                    ", " + json.dumps([issue(3, "S003", state="closed", reason="not_planned"),
                                       issue(1, "S001", state="closed", reason="completed")]) +
                    ", [], []); return { s: d.steps.map(function (x) { return x.status; }), proved: d.count.proved, v: d.verification.available }; })())")
        check(f"3. without the feed, no closed issue is shown as proved ({js})",
              js["proved"] == 0 and "proved" not in js["s"] and js["s"] == ["unknown", "unknown"] and js["v"] is False, js)
        line = run_js("JSON.stringify(window.QPCP.verificationLine({ available: false }))")
        check("3. without the feed the site says verification status is unavailable", "unavailable" in line, line)

        # 5. Programs.
        real = bs.read_tree(ROOT)
        ids = {p["id"] for p in real["programs"]}
        missing = [s["id"] for s in real["steps"] if s.get("program") not in ids]
        check(f"5. every step names a displayed program ({len(real['steps'])} steps)", not missing, missing)
        fake = {"format": 1, "run": {"url": "u", "attempt": 1}, "verifiedAt": "t", "evidence": {
            "commit": real["commit"], "toolchain": "", "mathlib": "", "items": [
                {"kind": "proof", "id": i, "declaration": f"QPCP.Proof.{i}", "path": f["path"], "blob": f["blob"],
                 "verdict": "ACCEPTED", "statementDigest": "d" * 64, "dependsOn": [],
                 "statementPath": "QPCP/Statements.lean", "statementLine": 1}
                for i, f in sorted(real["proofs"].items())]}}
        doc = bs.assemble(real, [], [], [], [], record=fake)
        for key in ("proved", "refuted", "pending", "claimed", "open", "retired"):
            total = sum(p["count"][key] for p in doc["programs"])
            check(f"5. program counts sum to the total: {key} {total} = {doc['count'][key]}", total == doc["count"][key])
        check(f"5. with every proof on main verified, {doc['count']['proved']} proved and none pending",
              doc["count"]["proved"] == len(real["proofs"]) and doc["count"]["pending"] == 0)

        # 10. S059's page data, from a record built from the real tree at HEAD.
        head = git(ROOT, "rev-parse", "HEAD")
        contribs = vr.tree_contributions(ROOT, head)
        kinds = {v: k for k, v in vr.KINDS.items()}
        items = [{"kind": kinds[str(Path(p).parent)], "id": Path(p).stem,
                  "declaration": f"{vr.DECL_NS[kinds[str(Path(p).parent)]]}.{Path(p).stem}", "path": p, "blob": b,
                  "verdict": "ACCEPTED", "statementDigest": "d" * 64, "dependsOn": []} for p, b in contribs.items()]
        real_rec = vr.build_record([{"format": vr.EVIDENCE_FORMAT, "only": None, "shard": [1, 1], "replayOnly": False,
                                     "commit": head, "inputs": vr.tree_inputs(ROOT, head), "assignment": vr.ASSIGNMENT,
                                     "items": items}],
                                   ROOT, head, "https://github.com/o/r/actions/runs/1/attempts/1", 1)
        s059_blob = contribs["QPCP/Proofs/S059.lean"]
        first59 = {"commit": head, "position": 1, "record": f"records/{head}.json", "verifiedAt": "t"}
        real_rec["publication"] = {"recordCommit": "b" * 40, "recordCommits": {f"records/{head}.json": "b" * 40},
                                   "index": {"format": 1, "entries": {f"proof:S059:{s059_blob}": {
                                       "kind": "proof", "id": "S059", "path": "QPCP/Proofs/S059.lean", "blob": s059_blob,
                                       "verified": [first59], "first": first59, "last": first59}}}}
        page = by_id(bs.assemble(bs.read_tree(ROOT), [], [], [], [], record=real_rec, repo="nareshgoud274/qpcp-proofs"))
        v59 = page["S059"]["verified"] or {}
        d59 = v59.get("statementDefinition") or {}
        check("10. S059: the definition its statement names, with its source and lines",
              d59.get("name") == "QPCP.Promise.BoolGroundEnergy" and d59.get("path") == "QPCP/Promise.lean"
              and "def BoolGroundEnergy : Prop :=" in d59.get("source", "") and d59.get("line", 0) <= d59.get("endLine", -1), d59)
        promise = (ROOT / "QPCP" / "Promise.lean").read_text().splitlines()
        check("10. S059: those lines are the definition's source in QPCP/Promise.lean at the verified commit",
              d59 and "\n".join(promise[d59["line"] - 1:d59["endLine"]]) == d59["source"])
        check("10. S060, a statement written out in full, names no definition",
              (page["S060"]["verified"] or {}).get("statementDefinition", "x") is None)
        check("10. S059: the citation is pinned to the publishing site-data commit",
              v59.get("citeUrl") == f"https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs/{'b' * 40}/records/{head}.json", v59.get("citeUrl"))
        check("10. S059: the reproduce command and its expected output",
              v59.get("reproduce") == {"command": "python3 -I scripts/sandbox_verify.py record --only QPCP.Proofs.S059",
                                       "expect": "ACCEPTED: proof S059", "commit": head}, v59.get("reproduce"))
        check("10. S059: the first verification of this exact file", (v59.get("firstVerified") or {}).get("blob") == s059_blob)

        # 10. The definition finder on synthetic modules (#155 review): comments are never code,
        # names are matched in full, and zero or several matches show no source.
        drepo = base / "defs"
        (drepo / "QPCP").mkdir(parents=True)
        stmts = {"S001": "QPCP.Foo.Whole", "S002": "QPCP.Foo.Gappy", "S003": "QPCP.Foo.Missing",
                 "S004": "QPCP.Foo.Shared", "S005": "QPCP.Bar.Shared", "S006": "QPCP.Foo.Twice",
                 "S007": "QPCP.Foo.Nested"}
        (drepo / "QPCP" / "Statements.lean").write_text(
            "namespace QPCP.Statement\n\n/-\ndef S001 : Prop := QPCP.Foo.Decoy\n-/\n\n"
            + "".join(f"def {i} : Prop := {n}\n\n" for i, n in stmts.items()) + "end QPCP.Statement\n")
        (drepo / "QPCP" / "Foo.lean").write_text(
            "namespace QPCP.Foo\n\nsection Inner\nend Inner\n\nnoncomputable section\n\n"
            # A commented-out def directly above the real one, then the real one with its doc-comment.
            "-- note\n-- def Whole : Prop := False\n/-\nAn old example:\ndef Whole : Prop := False\n-/\n"
            "/-- Whole. -/\ndef Whole : Prop :=\n  True\n\n"
            "def Gappy : Prop :=\n  True ∧\n\n  True\n\n"
            # A nested block comment whose inner close must not end the outer one.
            "/- outer /- inner -/\ndef Nested : Prop := False\n-/\ndef Nested : Prop :=\n  True\n\n"
            "def Shared : Prop := True\n\n"
            "def Twice : Prop := True\n\nend\n\nend QPCP.Foo\n")
        (drepo / "QPCP" / "Bar.lean").write_text(
            "namespace QPCP.Bar\n\n/-- The other Shared. -/\ndef Shared : Prop := False\n\nend QPCP.Bar\n\n"
            "namespace QPCP.Foo\n\ndef Twice : Prop := False\n\nend QPCP.Foo\n")
        git(drepo, "init", "-q", "-b", "main")
        git(drepo, "add", "-A")
        git(drepo, "commit", "-q", "-m", "d")
        dsha = git(drepo, "rev-parse", "HEAD")
        found = {i: vr.statement_definition(drepo, dsha, *vr.statement_location(drepo, dsha, "proof", i)) for i in stmts}
        check("10. the statement's own line is the real `def S001`, not the commented-out one",
              vr.statement_location(drepo, dsha, "proof", "S001")[1] == 7, vr.statement_location(drepo, dsha, "proof", "S001"))
        check("10. a commented-out def above the real one is never shown: the real one, with its doc-comment",
              found["S001"]["source"] == "/-- Whole. -/\ndef Whole : Prop :=\n  True" and "False" not in found["S001"]["source"]
              and found["S001"]["located"] == "text", found["S001"])
        check("10. a definition with a blank line inside is shown whole",
              found["S002"]["source"] == "def Gappy : Prop :=\n  True ∧\n\n  True", found["S002"])
        check("10. a nested block comment hides the def inside it", found["S007"]["source"] == "def Nested : Prop :=\n  True",
              found["S007"])
        check("10. the same short name in two namespaces: each statement gets its own",
              found["S004"]["source"] == "def Shared : Prop := True" and found["S004"]["path"] == "QPCP/Foo.lean"
              and found["S005"]["source"] == "/-- The other Shared. -/\ndef Shared : Prop := False"
              and found["S005"]["path"] == "QPCP/Bar.lean", (found["S004"], found["S005"]))
        check("10. the same full name declared twice is ambiguous: no source, both files to look at",
              found["S006"]["source"] is None and found["S006"]["located"] == "ambiguous"
              and found["S006"]["files"] == ["QPCP/Bar.lean", "QPCP/Foo.lean"], found["S006"])
        check("10. a name no maintainer-written module defines: not found, no source",
              found["S003"]["source"] is None and found["S003"]["located"] == "not found", found["S003"])
        loc = {"name": "QPCP.Foo.Whole", "module": "QPCP.Foo", "line": 14, "endLine": 16}
        sp, sl = vr.statement_location(drepo, dsha, "proof", "S001")
        lean = vr.statement_definition(drepo, dsha, sp, sl, loc, True)
        check("10. a location Lean reported is preferred and shown exactly",
              lean["located"] == "lean" and lean["source"] == "/-- Whole. -/\ndef Whole : Prop :=\n  True", lean)
        bad = vr.statement_definition(drepo, dsha, sp, sl, dict(loc, line=9, endLine=12), True)
        check("10. a Lean location that does not hold a declaration of that name shows nothing, not a guess",
              bad["source"] is None and bad["located"] == "not found", bad)
        check("10. when Lean ran and reported no location, the statement is not one name",
              vr.statement_definition(drepo, dsha, sp, sl, None, True) is None)
        for desc, odd in (("a module outside QPCP/*.lean", dict(loc, module="Mathlib")),
                          ("a line past the end", dict(loc, endLine=999))):
            got = vr.statement_definition(drepo, dsha, sp, sl, odd, True)
            check(f"10. a Lean location naming {desc} shows nothing", got["source"] is None, got)

        # 6. The builder refuses anything but a complete, accepted run at the commit.
        cases = [
            ("an --only run", [evidence_for(repo, c2, only=["QPCP.Proofs.S001"])], "partial"),
            ("a replay-only run", [evidence_for(repo, c2, replayOnly=True)], "replay-only"),
            ("one shard of two", [evidence_for(repo, c2, shard=[1, 2])], "is not one of the 1 shards"),
            ("evidence of format 1 (no commit, no inputs)", [dict(evidence_for(repo, c2), format=1)], "unknown evidence format"),
            ("a missing contribution", [dict(evidence_for(repo, c2), items=evidence_for(repo, c2)["items"][:1])], "missing"),
            ("a blob that is not the file on main",
             [dict(evidence_for(repo, c2), items=[dict(i, blob="0" * 40) for i in evidence_for(repo, c2)["items"]])], "verified bytes"),
            ("a wrong declaration",
             [dict(evidence_for(repo, c2), items=[dict(i, declaration="QPCP.Proof.X") for i in evidence_for(repo, c2)["items"]])], "declaration"),
        ]
        for desc, docs, want in cases:
            try:
                vr.build_record(docs, repo, c2, "u", 1)
                check(f"6. refuses {desc}", False, "built")
            except vr.Fault as e:
                check(f"6. refuses {desc}", want in str(e), e)

        # 11. Shards: exactly one document per shard of the workflow's N, one commit, the tracked files at it,
        # every contribution listed once by its own shard, the union the tree; anything else publishes nothing.
        srepo = base / "shards" / "main"
        (srepo / "QPCP" / "Proofs").mkdir(parents=True)
        ids = [f"S{i:03d}" for i in range(1, 42)]
        (srepo / "QPCP" / "Statements.lean").write_text(
            "namespace QPCP.Statement\n\n" + "".join(f"def {i} : Prop := True\n\n" for i in ids) + "end QPCP.Statement\n")
        (srepo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        (srepo / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": MATHLIB}]}))
        for i in ids[:40]:
            (srepo / "QPCP" / "Proofs" / f"{i}.lean").write_text(PROOF.format(i=i))
        git(srepo, "init", "-q", "-b", "main")
        git(srepo, "add", "-A")
        git(srepo, "commit", "-q", "-m", "forty")
        sa = git(srepo, "rev-parse", "HEAD")
        (srepo / "QPCP" / "Proofs" / "S041.lean").write_text(PROOF.format(i="S041"))
        git(srepo, "add", "-A")
        git(srepo, "commit", "-q", "-m", "forty-one")
        sb = git(srepo, "rev-parse", "HEAD")
        url = "https://github.com/o/r/actions/runs/1/attempts/1"
        four = shard_docs(srepo, sb, 4)
        check("11. the assignment gives every shard of 4 some of the 41 contributions",
              all(d["items"] for d in four) and sum(len(d["items"]) for d in four) == 41, [len(d["items"]) for d in four])
        r4 = vr.build_record(four, srepo, sb, url, 1, shards=4)
        r1 = vr.build_record(shard_docs(srepo, sb, 1), srepo, sb, url, 1, shards=1)
        check("11. four shards build the same record as one run (evidence and display): the published format is unchanged",
              r4["evidence"] == r1["evidence"] and r4["display"] == r1["display"] and r4["format"] == 1
              and len(r4["evidence"]["items"]) == 41)
        check("11. the record carries no shard, commit-list or input field of the evidence",
              set(r4) == {"format", "evidence", "display", "run", "verifiedAt"}
              and set(r4["evidence"]) == {"commit", "toolchain", "mathlib", "items"})
        moved = next(d for d in four if len(d["items"]) > 1)
        other = next(d for d in four if d is not moved)
        stray = moved["items"][0]
        old = shard_docs(srepo, sa, 4)

        def with_(k, **kv):
            return [dict(d, **kv) if d["shard"][0] == k else d for d in four]
        k0 = moved["shard"][0]
        cases = [
            ("a gap (a shard leaves out one of its contributions)",
             with_(k0, items=moved["items"][1:]), "missing"),
            ("an overlap (a contribution listed by a shard it does not belong to)",
             [dict(d, items=d["items"] + [stray]) if d is other else d for d in four], "belongs to shard"),
            ("an overlap (a contribution listed twice by its own shard)",
             with_(k0, items=moved["items"] + [stray]), "listed twice"),
            ("a wrong commit (every shard verified the parent)", [dict(d, commit=sa) for d in four], "verified commit"),
            ("shards from two commits", [old[0], *four[1:]], "verified commit"),
            ("a checkout whose tracked files had changed", with_(k0, inputs=dict(moved["inputs"], **{"QPCP/Statements.lean": "0" * 40})),
             "tracked files are not those at"),
            ("a shard with no list of tracked files", with_(k0, inputs=None), "no list of tracked files"),
            ("a shard missing", four[:2] + four[3:], "re-run all jobs"),
            ("a shard missing says why a partial re-run cannot publish", four[1:],
             "after some shard had passed, only the others ran again and the shards that passed have no evidence in it"),
            ("a shard missing says a re-run of every failed shard can publish", four[1:],
             "When every shard had failed, re-running the failed jobs re-runs them all, and can publish"),
            ("a shard failed (a verdict other than ACCEPTED)",
             with_(k0, items=[dict(moved["items"][0], verdict="REJECTED", statementDigest=""), *moved["items"][1:]]),
             "a record is made only of a run that accepted everything"),
            ("an extra shard (shard 5 of 4)", four + [dict(four[0], shard=[5, 4], items=[])], "not one of the 4 shards"),
            ("an extra shard (a second document for one shard)", four + [dict(four[1], items=[])], "two documents for shard"),
            ("shards of another N than the workflow's", shard_docs(srepo, sb, 2), "not one of the 4 shards"),
            ("another assignment", with_(k0, assignment="round robin"), "did not use the assignment"),
            ("no evidence at all", [], "no evidence"),
        ]
        for desc, docs, want in cases:
            try:
                vr.build_record(docs, srepo, sb, url, 1, shards=4)
                check(f"11. publishes nothing: {desc}", False, "built")
            except vr.Fault as e:
                check(f"11. publishes nothing: {desc}", want in str(e), e)
        try:
            vr.build_record(shard_docs(srepo, sb, 4), srepo, sb, url, 1, shards=3)
            check("11. N is the workflow's: four documents refused when the workflow says 3", False, "built")
        except vr.Fault as e:
            check("11. N is the workflow's: four documents refused when the workflow says 3", "not one of the 3" in str(e), e)
        check("11. the assignment is deterministic, and the same under another PYTHONHASHSEED",
              [vr.shard_of(i, 4) for i in ids] == [vr.shard_of(i, 4) for i in ids]
              and subprocess.run([sys.executable, "-I", "-c",
                                  "import importlib.util,sys;s=importlib.util.spec_from_file_location('v',sys.argv[1]);"
                                  "v=importlib.util.module_from_spec(s);s.loader.exec_module(v);"
                                  "print([v.shard_of(f'S{i:03d}',4) for i in range(1,42)])",
                                  str(ROOT / "scripts" / "verification_record.py")],
                                 env={"PYTHONHASHSEED": "12345", "PATH": os.environ.get("PATH", "")},
                                 capture_output=True, text=True).stdout.strip() == str([vr.shard_of(i, 4) for i in ids]))
        before = {d["shard"][0]: {i["id"] for i in d["items"]} for d in old}
        after = {d["shard"][0]: {i["id"] for i in d["items"]} for d in four}
        check("11. adding one contribution (S041) puts it in exactly one shard and moves no other",
              all(after[k] - before[k] <= {"S041"} and before[k] <= after[k] for k in after)
              and sum("S041" in after[k] for k in after) == 1, (before, after))
        big = [f"S{i:03d}" for i in range(1, 501)] + [f"L{i}" for i in range(1, 51)]
        check("11. adding one contribution to 550 moves none of them, for N = 2..8",
              all([vr.shard_of(i, n) for i in big] == [vr.shard_of(i, n) for i in big + ["S999"]][:-1] for n in range(2, 9)))
        real = [p.stem for p in (ROOT / "QPCP" / "Proofs").glob("*.lean")]
        counts = [sum(vr.shard_of(i, 4) == k for i in real) for k in range(1, 5)]
        check(f"11. on the real tree each of 4 shards has a share of the record ({counts})",
              min(counts) >= len(real) // 8, counts)
        svs = (ROOT / "scripts" / "sandbox_verify.py").read_text()
        check("11. the verifier selects a shard's contributions with the same shard_of, and no longer by position",
              "vr.shard_of(mods[s].ident, n) == k" in svs and "i % n == k - 1" not in svs
              and 'opts["assignment"] = vr.ASSIGNMENT' in svs and '"assignment": opts.get("assignment")' in svs)
        check("11. the verifier loads the assignment only for --shard (no other command reads verification_record.py)",
              svs.count('"scripts" / "verification_record.py")') == 1 and svs.count("= shard_assignment()") == 1
              and re.search(r"(?m)^[A-Za-z_]+ = .*verification_record", svs) is None
              and "vr = shard_assignment()" in svs.split("def cmd_record", 1)[1].split("\ndef ", 1)[0])
        # The two commands the workflows run, end to end: `evidence` per shard from the verifier's
        # record-items.json, then `build --shards 4` through main(), as publish and record coverage call it.
        run_dir = base / "shards" / "run"
        ref = run_dir / "reference.ndjson"
        run_dir.mkdir(parents=True)
        ref.write_text("")
        tree = vr.tree_contributions(srepo, sb)
        git(srepo, "checkout", "-q", sb)
        for k in range(1, 5):
            work = run_dir / f"work{k}"
            (work / "result").mkdir(parents=True)
            mine = sorted(p for p in tree if vr.shard_of(Path(p).stem, 4) == k)
            (work / "result" / "record-items.json").write_text(json.dumps({
                "only": None, "shard": [k, 4], "replayOnly": False, "locatedByLean": False, "assignment": vr.ASSIGNMENT,
                "items": [{"kind": "proof", "id": Path(p).stem, "module": f"QPCP.Proofs.{Path(p).stem}",
                           "declaration": f"QPCP.Proof.{Path(p).stem}", "path": p, "blob": tree[p], "verdict": "ACCEPTED",
                           "reason": "", "references": [{"path": str(ref), "sha256": "e" * 64}], "statementDefinition": None}
                          for p in mine]}))
            (run_dir / "evidence").mkdir(exist_ok=True)
            vr.cmd_evidence(work, run_dir / "evidence" / f"{k}.json", root=srepo)
        ev3 = json.loads((run_dir / "evidence" / "3.json").read_text())
        check("11. `evidence` writes format 2 with the checkout's commit, its inputs and the assignment",
              ev3["format"] == 2 and ev3["commit"] == sb and ev3["inputs"] == vr.tree_inputs(srepo, sb)
              and ev3["assignment"] == vr.ASSIGNMENT and ev3["shard"] == [3, 4], {k: ev3[k] for k in ("format", "commit", "shard")})
        out = run_dir / "record.json"
        build = ["verification_record.py", "build", "--evidence-dir", str(run_dir / "evidence"), "--sha", sb,
                 "--repo", str(srepo), "--run-url", url, "--attempt", "1", "--shards", "4", "--out", str(out)]
        rc = vr.main(build)
        check("11. `build --shards 4` on the four shards' evidence makes the record of all 41", rc == 0 and out.exists()
              and len(json.loads(out.read_text())["evidence"]["items"]) == 41, rc)
        (run_dir / "evidence" / "2.json").unlink()
        out.unlink()
        check("11. `build --shards 4` without shard 2's evidence exits non-zero and writes no record",
              vr.main(build) != 0 and not out.exists())
        check("11. `build` without --shards is refused (N must come from the workflow)",
              vr.main([a for a in build if a not in ("--shards", "4")]) != 0 and not out.exists())
        # 11. A shard fails when anything in its closure fails, though it lists only its own contributions:
        # the real `record --shard` command, with a stand-in verifier (no Lean, no sandbox).
        sv = load("sandbox_verify")
        a_id = next(i for i in ids if vr.shard_of(i, 4) != vr.shard_of("S002", 4))
        b_id, ka, kb = "S002", vr.shard_of(a_id, 4), vr.shard_of("S002", 4)

        def stub_mod(ident, imports=()):
            m = sv.Module.__new__(sv.Module)
            m.kind, m.ident, m.name = "proof", ident, f"QPCP.Proofs.{ident}"
            m.rel, m.data = Path("QPCP/Proofs") / f"{ident}.lean", f"-- {ident}\n".encode()
            m.imports = ["QPCP.Statements", *imports]
            m.verdict, m.reason, m.export, m.references, m.deps = None, "", None, [], []
            return m

        def run_record(shard, rejected=(), replay_only=False):
            mods = {m.name: m for m in [stub_mod(i, [f"QPCP.Proofs.{b_id}"] if i == a_id else []) for i in ids[:10] + [a_id]]}
            seen = {}

            class StubVerifier:
                def __init__(self, env, mods_, jobs):
                    self.mods = mods_

                def compile_all(self, names):  # every module compiles
                    seen["compiled"] = set(names)

                def verify_all(self, names, replay_only=False):
                    seen["verified"] = set(names)
                    for n in names:
                        m = self.mods[n]
                        if m.ident in rejected:
                            m.verdict, m.reason = "REJECTED", "stand-in: rejected at verification"
                        else:
                            m.verdict = sv.REPLAYED_ONLY if replay_only else "ACCEPTED"

            class StubEnv:
                work = run_dir / f"stub-{len(list(run_dir.glob('stub-*')))}"

                def setup(self):
                    (self.work / "result").mkdir(parents=True)

                def trusted_build(self):
                    pass
            saved = (sv.tree_modules, sv.Verifier, sv.replay_trusted, sv.statement_locations)
            sv.tree_modules, sv.Verifier = (lambda: mods), StubVerifier
            sv.replay_trusted, sv.statement_locations = (lambda env: None), (lambda env: None)
            env, out = StubEnv(), io.StringIO()
            try:
                with contextlib.redirect_stdout(out):
                    rc = sv.cmd_record(env, {"skip_scan": True, "only": None, "shard": shard, "jobs": 1,
                                             "replay_only": replay_only})
            finally:
                sv.tree_modules, sv.Verifier, sv.replay_trusted, sv.statement_locations = saved
            listed = [i["id"] for i in json.loads((env.work / "result" / "record-items.json").read_text())["items"]]
            return rc, listed, seen, out.getvalue()
        rc, listed, seen, out = run_record((ka, 4), rejected={b_id})
        check(f"11. a cross-shard import is in the closure shard {ka} compiles and verifies ({a_id} imports {b_id} of shard {kb})",
              f"QPCP.Proofs.{b_id}" in seen["compiled"] and f"QPCP.Proofs.{b_id}" in seen["verified"], seen)
        check(f"11. shard {ka} fails when {b_id} (shard {kb}) compiles but is rejected at verification, and names it",
              rc == 1 and f"REJECTED: proof {b_id} (needed by this shard's contributions)" in out, (rc, out[-400:]))
        check(f"11. ... and its evidence still lists only its own contributions ({a_id}, ACCEPTED), not {b_id}",
              a_id in listed and b_id not in listed and all(vr.shard_of(i, 4) == ka for i in listed), listed)
        rc, listed, _, out = run_record((ka, 4))
        check(f"11. control: with {b_id} accepted, shard {ka} passes", rc == 0 and out.rstrip().splitlines()[-1].startswith("ACCEPTED"),
              (rc, out[-300:]))
        rc, _, _, out = run_record((ka, 4), replay_only=True)
        check("11. control: a replay-only shard whose closure replayed still exits 3, never 0", rc == 3, (rc, out[-300:]))
        rc1, listed1, _, out1 = run_record((1, 1), rejected={b_id})
        rc0, listed0, _, out0 = run_record(None, rejected={b_id})
        check("11. with one shard nothing changes: the same exit, listing and output as an unsharded run",
              rc1 == rc0 == 1 and listed1 == listed0 and out1 == out0 and "needed by this shard" not in out1, (rc1, rc0))
        wt = vr.worktree_inputs(srepo)
        check("11. the working-tree inputs of an unchanged checkout are Git's at its commit", wt == vr.tree_inputs(srepo, sb), wt)
        (srepo / "QPCP" / "Statements.lean").write_text("-- changed after checkout\n")
        check("11. a checkout changed before the trusted build does not match Git's inputs",
              vr.worktree_inputs(srepo) != vr.tree_inputs(srepo, sb))
        git(srepo, "checkout", "-q", "--", ".")
        # 11. The inputs are every tracked file, not a list: each file the record path reads (the
        # toolchain files, the maintainer modules, the verifier's scripts, the files check.py reads and
        # the two install scripts the jobs run) and any other tracked file, changed, deleted or added
        # to the index in the shard's checkout, makes build refuse, naming it.
        READ_BY_THE_RECORD = ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "QPCP/Statements.lean",
                              "scripts/sandbox_verify.py", "scripts/verify_export.py", "scripts/check.py",
                              "scripts/limit_exec.py", "scripts/logsafe.py", "scripts/verification_record.py",
                              "scripts/command_tokens.txt", "steps.json", "retired.json", "programs.json",
                              "scripts/install_elan.sh", "scripts/install_sandbox.sh"]
        real_inputs = vr.tree_inputs(ROOT, git(ROOT, "rev-parse", "HEAD"))
        check("11. every file the record path reads is tracked at HEAD, so it is among the shard's inputs",
              all(f in real_inputs for f in READ_BY_THE_RECORD) and len(real_inputs) == len(git(ROOT, "ls-tree", "-r", "--name-only", "HEAD").splitlines()),
              [f for f in READ_BY_THE_RECORD if f not in real_inputs])
        for f in READ_BY_THE_RECORD + ["README.md"]:
            (srepo / f).parent.mkdir(parents=True, exist_ok=True)
            if not (srepo / f).exists():
                (srepo / f).write_text(f"stand-in for {f}\n")
        git(srepo, "add", "-A")
        git(srepo, "commit", "-q", "-m", "the files the record path reads")
        sc = git(srepo, "rev-parse", "HEAD")
        base_docs = shard_docs(srepo, sc, 4)
        vr.build_record(base_docs, srepo, sc, url, 1, shards=4)

        def refused_with(inputs, name):
            try:
                vr.build_record([dict(d, inputs=inputs) if d["shard"][0] == k0 else d for d in base_docs], srepo, sc, url, 1, shards=4)
                return False
            except vr.Fault as e:
                return "tracked files are not those at" in str(e) and name in str(e)
        bad = []
        for f in READ_BY_THE_RECORD + ["README.md"]:
            data = (srepo / f).read_bytes()
            (srepo / f).write_bytes(data + b"\n-- changed\n")
            changed = refused_with(vr.worktree_inputs(srepo), f)
            (srepo / f).unlink()
            deleted = refused_with(vr.worktree_inputs(srepo), f)
            (srepo / f).write_bytes(data)
            if not (changed and deleted):
                bad.append(f)
        check("11. changing or deleting any one of them (or README.md, on no list) makes build refuse, naming it", bad == [], bad)
        (srepo / "new.txt").write_text("added\n")
        git(srepo, "add", "new.txt")
        check("11. a file added to the checkout's index makes build refuse", refused_with(vr.worktree_inputs(srepo), "new.txt"))
        git(srepo, "rm", "-q", "--cached", "new.txt")
        (srepo / "new.txt").unlink()
        check("11. the unchanged checkout matches again", vr.worktree_inputs(srepo) == vr.tree_inputs(srepo, sc))

        # 7. The workflows.
        vm = (ROOT / ".github" / "workflows" / "verify-main.yml").read_text()
        jobs = dict(re.findall(r"(?ms)^  ([\w-]+):\n(.*?)(?=^  [\w-]+:\n|\Z)", vm.split("\njobs:\n", 1)[1]))
        check("7. verify-main: the workflow default is read-only", re.search(r"(?m)^permissions:\n  contents: read$", vm))
        check("7. verify-main: the verify job asks for no write permission", "write" not in jobs.get("verify", "write"))
        check("7. verify-main: the workflow-level permissions are exactly contents: read, and the verify job sets none",
              re.search(r"(?m)^permissions:\n  contents: read\n\n", vm) is not None and "permissions" not in jobs.get("verify", "permissions"))
        pub = jobs.get("publish", "")
        check("7. verify-main: only the publish job can write, and it needs verify",
              "contents: write" in pub and re.search(r"(?m)^    needs: verify$", pub) is not None
              and sum("write" in body for body in jobs.values()) == 1)
        check("7. verify-main: publish runs on main only and never with always()",
              "github.ref == 'refs/heads/main'" in pub and "always()" not in pub)
        check("7. verify-main: publish runs no Lean, lake, elan or sandbox",
              not re.search(r"\b(lake|lean|elan|bwrap|install_sandbox|install_elan|sandbox_verify)\b", pub))
        perms = re.search(r"(?m)^    permissions:\n((?:      .*\n)+)", pub)
        check("7. verify-main: publish may write contents and actions, nothing else",
              perms is not None and [l.strip() for l in perms.group(1).splitlines() if not l.strip().startswith("#")]
              == ["contents: write", "actions: write"], perms and perms.group(1))
        last = pub.rstrip().rsplit("\n      - name:", 1)[1]
        check("7. verify-main: publish's last step starts status, only for a dispatched run, and only that; "
              "a failed request is reported loudly but does not turn verify-main red",
              "if: github.event_name == 'workflow_dispatch'\n" in last
              and '          timeout 60 gh api -X POST "repos/$REPO/actions/workflows/status.yml/dispatches" -f ref=main \\\n'
                  '            || echo "::error::the record is published, but status could not be started' in last
              and pub.count("dispatches") == 1 and "continue-on-error" not in pub, last)
        st = (ROOT / ".github" / "workflows" / "status.yml").read_text()
        check("7. status: site-data is no longer re-created or force-pushed",
              "git init" not in st and not re.search(r"git push[^\n]*(\s-f\b|--force)", st))
        sdp = (ROOT / "scripts" / "site_data.py").read_text()
        check("7. site_data.py never force-pushes",
              not re.search(r'"push"[^\n]*("-f"|"--force"|\+HEAD)', sdp) and '"push", "-q", "origin", f"HEAD:' in sdp)
        check("7. status: rebuilds when verify-main completes", "workflow_run" in st and "verify-main" in st)
        # 7. Shards: N, the coverage check and "every shard succeeded" cannot be dropped silently.
        N = 4
        want_matrix = "        shard: [" + ", ".join(f'"{k}/{N}"' for k in range(1, N + 1)) + "]\n"
        ver = jobs.get("verify", "")
        check(f"7. verify-main: the verify job is a matrix of exactly the {N} shards 1/{N}..{N}/{N}, fail-fast off",
              ver.count("        shard: [") == 1 and want_matrix in ver and "      fail-fast: false\n" in ver, ver[:600])
        check("7. verify-main: each shard runs the record command for its own shard, and hands over its evidence",
              'sandbox_verify.py record --shard "$SHARD"' in ver and "SHARD: ${{ matrix.shard }}" in ver
              and "verification_record.py evidence" in ver and "evidence-${{ github.run_attempt }}-${{ strategy.job-index }}" in ver)
        check("7. verify-main: each shard has its own time limit of 120 minutes",
              re.findall(r"(?m)^    timeout-minutes: (\d+)$", ver) == ["120"], ver[:300])
        check(f"7. verify-main: publish builds the record with --shards {N}, from this attempt's evidence only",
              f'SHARDS: "{N}"' in pub and '--shards "$SHARDS"' in pub and "pattern: evidence-${{ github.run_attempt }}-*" in pub)
        check("7. verify-main: publish has no status condition of its own (so it needs every shard's success)",
              re.search(r"(?m)^    if: github.ref == 'refs/heads/main'$", pub) is not None
              and not re.search(r"\b(always|failure|cancelled|success)\(\)", pub) and "continue-on-error" not in pub)
        cy = (ROOT / ".github" / "workflows" / "check.yml").read_text()
        cj = dict(re.findall(r"(?ms)^  ([\w-]+):\n(.*?)(?=^  [\w-]+:\n|\Z)", cy.split("\njobs:\n", 1)[1]))
        rec, cov, chk, prj = cj.get("record", ""), cj.get("record-coverage", ""), cj.get("check", ""), cj.get("pull-request", "")
        check(f"7. check: the record shards are the same {N}, maintainer only, the same command, 120 minutes each",
              want_matrix in rec and rec.count("        shard: [") == 1 and "if: needs.route.outputs.maintainer == 'true'" in rec
              and 'sandbox_verify.py record --shard "$SHARD"' in rec and "      fail-fast: false\n" in rec
              and re.findall(r"(?m)^    timeout-minutes: (\d+)$", rec) == ["120"], rec[:600])
        check(f"7. check: record coverage needs the shards, with no status condition, and runs the publish checks with --shards {N}",
              "    needs: [route, record]\n" in cov and "if: needs.route.outputs.maintainer == 'true'\n" in cov
              and not re.search(r"\b(always|failure|cancelled|success)\(\)", cov) and f'SHARDS: "{N}"' in cov
              and '--shards "$SHARDS"' in cov and "verification_record.py build" in cov
              and "pattern: record-evidence-${{ github.run_attempt }}-*" in cov and "write" not in cov)
        check("7. check: nothing in the record jobs publishes (no site_data, no write permission)",
              "site_data" not in rec + cov and "permissions" not in rec + cov)
        check("7. check: the required job needs both, and on the maintainer route requires both to succeed",
              "needs: [route, research, pull-request, attack-tests, record, record-coverage]" in chk
              and "RECORD: ${{ needs.record.result }}" in chk and "RECORD_COVERAGE: ${{ needs.record-coverage.result }}" in chk
              and 'maintainer:true)    want="skipped success success success success"' in chk
              and '"$RESEARCH $PULL_REQUEST $ATTACK_TESTS $RECORD $RECORD_COVERAGE" != "$want"' in chk)
        check("7. check: the pull request job no longer runs the record (the shards do), and is limited to 60 minutes",
              "sandbox_verify.py record" not in prj and re.findall(r"(?m)^    timeout-minutes: (.*)$", prj) == ["60"])
        check("7. no continue-on-error in the verify, record or coverage jobs, nor in publish",
              all("continue-on-error" not in body for body in (ver, rec, cov, pub)))
        check("7. check: each record shard's upload name carries the run attempt and its matrix index",
              "name: record-evidence-${{ github.run_attempt }}-${{ strategy.job-index }}\n" in rec)
        check("7. the coverage job and publish check the evidence against github.sha, the commit the shards checked out",
              re.search(r"(?m)^          SHA: \$\{\{ github\.sha \}\}$", cov) is not None
              and re.search(r"(?m)^          SHA: \$\{\{ github\.sha \}\}$", pub) is not None
              and '--sha "$SHA"' in cov and '--sha "$SHA"' in pub)

        def run_block(body, step):
            part = body.split(f"      - name: {step}\n", 1)[1]
            block = part.split("        run: |\n", 1)[1]
            return "".join(l[10:] + "\n" for l in block.split("\n") if l.startswith("          ") or not l.strip()).split("\n\n")[0]
        guards = {"publish": run_block(pub, "Build the record (exactly the 4 shards of this attempt, together the whole tree)"),
                  "record coverage": run_block(cov, "The shards cover the record exactly once (not published)")}
        for job, script in guards.items():
            tmp = Path(tempfile.mkdtemp(dir=base))
            (tmp / "evidence").mkdir()
            envs = {"RUNNER_TEMP": str(tmp), "ATTEMPT": "2", "SHARDS": "4", "SHA": "c" * 40, "RUN_URL": "u",
                    "PATH": os.environ.get("PATH", "")}
            r = subprocess.run(["bash", "-e", "-c", script], cwd=tmp, env=envs, capture_output=True, text=True)
            check(f"7. {job}: with no evidence of this attempt (a re-run of {job} alone) the step says so and to re-run all jobs",
                  r.returncode != 0 and "::error::no evidence of attempt 2" in r.stdout and "Re-run all jobs" in r.stdout
                  and "No such file" not in r.stderr, (r.returncode, r.stdout, r.stderr))
            (tmp / "evidence" / "record-evidence-2-0").mkdir()
            (tmp / "evidence" / "record-evidence-2-0" / "evidence.json").write_text("{}")
            r = subprocess.run(["bash", "-e", "-c", script], cwd=tmp, env=envs, capture_output=True, text=True)
            check(f"7. {job}: with evidence, the guard lets the step copy it and go on to build",
                  (tmp / "evidence-all" / "1.json").exists() and "no evidence" not in r.stdout, (r.stdout, r.stderr))
        job_limit = int(re.findall(r"(?m)^    timeout-minutes: (\d+)$", prj)[0])
        step_limits = [int(x) for x in re.findall(r"(?m)^        timeout-minutes: (\d+)$", prj)]
        check("7. check: no step inside the pull request job carries a time limit below the job's",
              all(x >= job_limit for x in step_limits)
              and not re.search(r"(?m)^        timeout-minutes: (?!\d+$)", prj), (job_limit, step_limits))
    except Exception as e:  # a crash is a failure, never a skip
        check("crashed", False, f"{type(e).__name__}: {e}")
    finally:
        shutil.rmtree(base, ignore_errors=True)
    # The decoy self-check: this whole file again with GIT_DIR and friends aimed at a decoy repository.
    hermetic_git.self_check(Path(__file__).resolve(), check)
    print(f"failed {fails}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
