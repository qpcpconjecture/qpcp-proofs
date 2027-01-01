#!/usr/bin/env python3
"""The form check of maintainer-added research and §8 decision records (scripts/research_records.py; #160 §8, §10.7).

  1. Schema: a valid §8 decision record passes; an impossible calendar date (day, month, hour, minute, second, a
     29 February outside a leap year) is rejected and a real leap day passes; a missing decider, authorization, date
     or exact request revision, an
     unsupported decision type or state, a definition decision that names no definition request, and a suitability
     judgement by anyone but a qualified person (or without a basis or confirming comment) are rejected.
  2. The tree check on real Git trees, through the exact command check.yml runs: an empty record set reports zero
     records checked; the four legacy files at their exact blobs are named and not checked; a valid maintainer-added
     decision record is checked for real; a malformed one fails; a multi-file maintainer change cannot bypass it (the
     whole tree is checked, not the diff); a changed legacy file, a Markdown "decision", a symbolic link, an
     executable and an unknown path are rejected, never skipped; a valid research record is checked by
     research_form.py.
  3. The workflow: the step runs on the maintainer route of the `pull request` job, with no skip or continue-on-error,
     so its failure fails the required `check`; and a contributor pull request adding a decision-record path is
     refused by the research route.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import hermetic_git  # noqa: E402

hermetic_git.isolate("qpcp-research-records-")
ENV = dict(os.environ)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


rr = load("research_records", ROOT / "scripts" / "research_records.py")
route = load("research_route", ROOT / "scripts" / "research_route.py")
T = load("test_research_helpers", ROOT / "tests" / "test_research.py")
fails = 0


def check(desc, ok, detail=""):
    global fails
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'}  {desc}" + ("" if ok else f": {str(detail)[:600]}"))


def decision(**over):
    r = {"schema": rr.SCHEMA, "type": "decision", "id": "def-tensor-norm", "revision": 1, "kind": "definition",
         "state": "selected-for-work", "subject": {"ref": "definition-request/tensor-norm.r2", "blob": "a" * 40},
         "decider": {"account": "9000900", "role": "maintainer"},
         "authorization": "The maintainer selects definition requests for work (section 8); no suitability judgement.",
         "date": "2026-12-22T10:00:00Z", "scope": "Selected for work only; conveys no judgement of suitability.",
         "conflicts": "None declared by the decider.",
         "confirmation": {"kind": "declared-only", "note": "Recorded by the publisher; no separate confirming comment."}}
    for k, v in over.items():
        if v is KeyError:
            r.pop(k, None)
        else:
            r[k] = v
    return json.dumps(r, indent=1).encode()


PATH = "research/decisions/def-tensor-norm.r1.json"


def form(path, data):
    try:
        rr.validate_decision(path, data)
        return "ACCEPTED"
    except rr.FormError as e:
        return f"REJECTED: {e}"


# 1. Schema.
print("1. the §8 decision schema")
check("1. a valid selected-for-work definition decision passes", form(PATH, decision()) == "ACCEPTED", form(PATH, decision()))
judged = decision(state="judged-suitable", decider={"account": "9000901", "role": "qualified-person"},
                  basis="Reviewed the exact definition at revision 2; suitable for the gap program's use.",
                  confirmation={"kind": "comment", "url": "https://github.com/qpcpconjecture/qpcp-proofs/issues/161#issuecomment-123"})
check("1. a suitability judgement by a qualified person with basis and confirming comment passes",
      form(PATH, judged) == "ACCEPTED", form(PATH, judged))
for desc, data, needle in (
        ("no decider", decision(decider=KeyError), "lacks"),
        ("no authorization", decision(authorization=KeyError), "lacks"),
        ("no date", decision(date=KeyError), "lacks"),
        ("a malformed date", decision(date="22 Dec 2026"), "date"),
        ("no exact request revision", decision(subject={"blob": "a" * 40}), "lacks"),
        ("a request named without its revision", decision(subject={"ref": "definition-request/tensor-norm"}), "subject.ref"),
        ("an unsupported decision type", decision(type="ruling"), "not supported"),
        ("an unsupported state", decision(state="approved"), "state"),
        ("a definition decision naming something other than a definition request",
         decision(subject={"ref": "map-entry/m1.r1"}), "definition-request"),
        ("suitability judged by the maintainer", decision(state="judged-suitable", basis="Looks fine to the maintainer here."),
         "qualified person"),
        ("suitability judged without a basis", decision(state="judged-suitable", decider={"account": "9000901", "role": "qualified-person"},
                                                       confirmation={"kind": "comment", "url": "https://github.com/o/r/issues/161#issuecomment-1"}),
         "basis"),
        ("suitability judged on a declared-only record", decision(state="not-suitable", decider={"account": "9000901", "role": "qualified-person"},
                                                                 basis="Reviewed the exact definition; not suitable as stated."),
         "confirming comment"),
        ("an extra key", decision(signoff="yes"), "unknown keys"),
        ("an id that is not the path's", decision(id="other"), "path")):
    got = form(PATH, data)
    check(f"1. rejected: {desc}", got.startswith("REJECTED") and needle in got, got)
# The date: the exact UTC spelling, and a real calendar instant (a bounded FormError otherwise).
for date in ("2026-02-30T10:00:00Z", "2026-13-01T10:00:00Z", "2026-12-22T24:00:00Z", "2026-12-22T10:60:00Z",
             "2026-12-22T10:00:60Z", "2026-02-29T10:00:00Z", "2026-99-99T99:99:99Z", "0000-01-01T00:00:00Z"):
    got = form(PATH, decision(date=date))
    check(f"1. rejected: an impossible date {date}", got == "REJECTED: `date` is not a real calendar instant "
          "(UTC, YYYY-MM-DDTHH:MM:SSZ)", got)
for date in ("2028-02-29T23:59:59Z", "2026-12-31T00:00:00Z"):
    got = form(PATH, decision(date=date))
    check(f"1. a real instant passes: {date}" + (" (a leap day)" if "02-29" in date else ""), got == "ACCEPTED", got)
for date in ("2026-12-22T10:00:00+00:00", "2026-12-22 10:00:00Z", "2026-12-22T10:00:00.5Z", "2026-1-2T10:00:00Z"):
    got = form(PATH, decision(date=date))
    check(f"1. rejected: not the exact UTC spelling {date!r}", got.startswith("REJECTED") and "date" in got, got)
check("1. rejected: a decision record at a path outside research/decisions/",
      form("research/admin/def-tensor-norm.r1.json", decision()).startswith("REJECTED"))


# 2. The tree check, on real Git trees, by the command check.yml runs.
def g(repo, *args):
    p = subprocess.run(["git", "-C", str(repo), "-c", "commit.gpgsign=false", *args], capture_output=True, env=ENV)
    if p.returncode:
        raise RuntimeError(p.stderr.decode("utf-8", "replace")[:300])
    return p.stdout.decode().strip()


WORKFLOW = (ROOT / ".github" / "workflows" / "check.yml").read_text()
step = re.search(r"\n      - name: (Maintainer-added research and §8 decision records[^\n]*)\n((?:        [^\n]*\n)+)", WORKFLOW)
RUN = None
if step:
    m = re.search(r"run: (.+)", step.group(2))
    RUN = m.group(1).strip() if m else None


def run_step(repo):
    """The step's own command line from check.yml, in the repository, with this branch's script."""
    argv = RUN.split()
    assert argv[:3] == ["python3", "-I", "scripts/research_records.py"], argv
    p = subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / "research_records.py"), *argv[3:]], cwd=str(repo),
                       capture_output=True, text=True, env=ENV)
    return p.returncode, p.stdout


def legacy_tree(d):
    for path in rr.LEGACY:
        (d / path).parent.mkdir(parents=True, exist_ok=True)
        (d / path).write_bytes(subprocess.run(["git", "-C", str(ROOT), "show", f"HEAD:{path}"], capture_output=True).stdout)


print("2. the tree check")
check("2. check.yml has the step and it runs the tree check", RUN is not None and RUN.startswith("python3 -I scripts/research_records.py check"),
      RUN)
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp) / "repo"
    d.mkdir()
    g(d, "init", "-q", "-b", "main")
    (d / "README.md").write_text("fixture\n")
    g(d, "add", "-A")
    g(d, "commit", "-q", "-m", "empty")
    code, out = run_step(d)
    check("2. an empty record set reports zero records checked", code == 0 and "0 records checked" in out, out)
    legacy_tree(d)
    g(d, "add", "-A")
    g(d, "commit", "-q", "-m", "legacy")
    code, out = run_step(d)
    check("2. the four legacy files at their exact blobs are named, not checked, and pass",
          code == 0 and out.count("LEGACY") == 4 and "0 records checked" in out and "4 legacy" in out, out)
    (d / PATH).parent.mkdir(parents=True, exist_ok=True)
    (d / PATH).write_bytes(decision())
    g(d, "add", "-A")
    g(d, "commit", "-q", "-m", "one maintainer-added decision record")
    code, out = run_step(d)
    check("2. a valid maintainer-added decision record is checked for real", code == 0 and "1 records checked (1 §8 decision"
          in out and "CHECKED: §8 decision def-tensor-norm r1" in out, out)
    good_research = T.dump(T.attempt("a1"))
    (d / "research/attempt-log").mkdir(parents=True, exist_ok=True)
    (d / "research/attempt-log/a1.r1.json").write_bytes(good_research if isinstance(good_research, bytes) else good_research.encode())
    g(d, "add", "-A")
    g(d, "commit", "-q", "-m", "a research record")
    code, out = run_step(d)
    check("2. a valid research record is checked by research_form.py", code == 0 and "CHECKED: research attempt-log a1 r1" in out, out)
    # A multi-file maintainer change: code, docs and a malformed decision record in one commit.
    (d / "scripts").mkdir(exist_ok=True)
    (d / "scripts/tool.py").write_text("print('unrelated')\n")
    (d / "docs.md").write_text("unrelated docs\n")
    bad = "research/decisions/def-other.r1.json"
    (d / bad).write_bytes(decision(id="def-other", decider=KeyError))
    g(d, "add", "-A")
    g(d, "commit", "-q", "-m", "a multi-file change carrying a malformed decision record")
    code, out = run_step(d)
    check("2. a malformed decision record fails the check, even inside a multi-file change (the whole tree is checked)",
          code == 1 and "REJECTED: research/decisions/def-other.r1.json" in out and "1 rejected" in out, out)
    g(d, "rm", "-q", bad)
    g(d, "commit", "-q", "-m", "remove it")
    code, out = run_step(d)
    check("2. with it removed the tree passes", code == 0, out)
    feb30 = "research/decisions/def-feb30.r1.json"
    (d / feb30).write_bytes(decision(id="def-feb30", date="2026-02-30T10:00:00Z"))
    g(d, "add", "-A")
    g(d, "commit", "-q", "-m", "a decision record with an impossible date")
    code, out = run_step(d)
    check("2. an impossible date (2026-02-30) fails the tree check CI runs",
          code == 1 and f"REJECTED: {feb30}: `date` is not a real calendar instant" in out and "1 rejected" in out, out)
    g(d, "rm", "-q", feb30)
    g(d, "commit", "-q", "-m", "remove it")
    code, out = run_step(d)
    check("2. with it removed the tree passes again", code == 0, out)
    for desc, prep, needle in (
            ("a changed legacy file", lambda: (d / "research/notes/N1.md").write_text("rewritten as a decision\n"), "legacy file may not change"),
            ("a Markdown decision", lambda: (d / "research/decisions/def-md.r1.md").write_text("decided\n"), "not a supported record path"),
            ("an unknown path", lambda: (d / "research/other.json").write_text("{}"), "not a supported record path"),
            ("a symbolic link", lambda: os.symlink("../README.md", d / "research/decisions/link.r1.json"), "not a regular file"),
            ("an executable record", lambda: ((d / "research/decisions/def-x.r1.json").write_bytes(decision(id="def-x")),
                                              os.chmod(d / "research/decisions/def-x.r1.json", 0o755)), "not a regular file")):
        head = g(d, "rev-parse", "HEAD")
        prep()
        g(d, "add", "-A")
        g(d, "commit", "-q", "-m", desc)
        code, out = run_step(d)
        check(f"2. rejected, never skipped: {desc}", code == 1 and needle in out, out)
        g(d, "reset", "-q", "--hard", head)
    code, out = run_step(d)
    check("2. back at the valid tree: passes", code == 0, out)


# 3. The workflow and the contributor route.
print("3. the workflow and the routes")
jobs = re.split(r"\n  (?=[a-z-]+:\n)", WORKFLOW)
pr_job = next((j for j in jobs if j.startswith("pull-request:")), "")
check("3. the step is in the `pull request` job", step is not None and step.group(0) in pr_job)
body = step.group(2) if step else ""
route_job = next((j for j in jobs if j.startswith("route:")), "")
declared = re.search(r"\n    outputs:\n((?:      [^\n]*\n)+)", route_job)
check("3. `maintainer` is a declared output of the route job, and the pull request job needs that job",
      declared is not None and re.search(r"^      maintainer: \$\{\{ steps\.who\.outputs\.maintainer \}\}$", declared.group(1), re.M)
      and "\n    needs: route\n" in pr_job, declared and declared.group(1))
attack = next((j for j in jobs if j.startswith("attack-tests:")), "")
m_cond = re.search(r"\n    if: (needs\.route\.outputs\.maintainer == 'true')\n", attack)
step_if = re.search(r"^        if: (.+)$", body, re.M)
check("3. the step's condition is the maintainer route's own: character-identical to the attack-tests job's, which the "
      "required check expects to succeed on that route",
      m_cond is not None and step_if is not None and step_if.group(1) == m_cond.group(1), (step_if and step_if.group(1)))
check("3. the contributor gate in the same job is the complementary condition",
      "if: needs.route.outputs.maintainer != 'true'\n" in pr_job)
check("3. the step uses the job's checkout (the merge tree at the repository root): no working-directory or other checkout",
      "working-directory" not in pr_job and pr_job.count("actions/checkout@") == 1)
check("3. no skip or masking: no continue-on-error, no `|| true`, no other condition",
      "continue-on-error" not in body and "|| true" not in body and body.count("if:") == 1, body)
check("3. the required `check` needs the `pull request` job to succeed on the maintainer route",
      "needs: [route, research, pull-request, attack-tests, record, record-coverage]" in WORKFLOW and 'maintainer:true)    want="skipped success success success success"' in WORKFLOW)
check("3. the job's condition runs it on the maintainer route",
      "if: needs.route.outputs.route == 'contribution' || needs.route.outputs.route == 'maintainer'" in pr_job)
for path in ("research/decisions/def-tensor-norm.r1.json", "research/decision/def-tensor-norm.r1.json"):
    try:
        got = route.classify_entries([("000000", "100644", "0" * 40, "a" * 40, "A", path)], 1, False, route._form())
    except route.RouteError as e:
        got = ("REJECTED", str(e))
    check(f"3. a contributor pull request adding {path} is refused by the research route", got[0] == "REJECTED", got)

print(f"{'FAILED' if fails else 'passed'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
