#!/usr/bin/env python3
"""Maintainer-admitted founding steps (MAINTAINERS.md, "Admitting founding steps").

  1. Every step from S061 on has an admission; S001-S060 have none. Each
     admission names a known kind and class and its record at exactly
     admissions/<id>.md, a regular file.
  2. Each record carries the standing line, its stable id, the statement
     exactly as QPCP/Statements.lean has it, the class and count kind of
     steps.json, the Mathlib pin of lake-manifest.json, and every required
     section (the shorter form of the discussion admissions decision for the
     steps admitted under it, section 15); it contains no proof.
  3. Statements and steps agree: every `def Sxxx : Prop` has one steps.json
     entry and every entry one definition; ids are unique and in order, so a
     dropped candidate leaves a gap and no id is reused.
  4. admission_of refuses malformed admissions: unknown kind or class, a record
     at another path, a missing record, a record that is a symbolic link.
  5. The feed counts admitted steps by kind, apart from each other and from the
     unclassified earlier steps; retired steps and lemmas are in neither, and a
     step carries its admission and admission commit.
  6. The site's line follows the status: "unproved" while open or claimed,
     never once proved; a formal proof is not called a specialist's review.
     The counts line names the three kinds and the unclassified steps.
  7. create_issues.py puts the standing line and the record in a new issue.
  8. Definitional compatibility exercises (#192): exactly S030 to S033 carry
     the label, keep their exercise designation and have no admission; the
     feed counts them apart from the admitted and the unclassified steps, and
     says how many of the proved they are; an unknown or malformed label is
     ignored; the site shows the label line and the counts. Display only.
  9. Founding batch 3: exactly S062, S067, S069 and S082 are added, each an
     exercise (exercise: true, difficulty 1, no deps) admitted as kind
     exercise, class lemma (the admitted kinds were then 8 exercise, 3 library
     application, 6 program target, and the steps 77; section 10 has the
     current totals). The exercise flag is separate from the kind buckets (S090
     and S104 are exercise-flagged library applications).
 10. Founding batch 4 (REVIEW055): exactly S070, S076, S077, S096, S097 and
     S101 are added, with no deps. S070 is an exercise (flag true, difficulty 1,
     kind exercise, class lemma); S076 a library-application bridge (class
     program-step, no exercise flag); S077, S096 and S097 program targets of
     difficulty 2; S101 a program target of difficulty 3 whose record states its
     dependence on the open S037 (attainment). S106 and S107 are not admitted
     and S066, S068, S083 and S095 are absent. (The admitted kinds were then 9
     exercise, 4 library application, 10 program target; classes 8 lemma, 15
     program-step; 16 exercise-flagged steps; and the steps 83; section 11 has
     the current totals.)
 11. Volume batch 1 (REVIEW265 candidates 1 and 2; request 068 section 8):
     exactly S108 to S112 are added, each of class lemma, with no deps, no
     exercise flag and no label, and each retains its valid admission record
     (proof and refutation files are the proof checker's); S108, S109 and S110 are
     program targets and S111 (a corollary of the proved S071 scaling) and
     S112 (PSD congruence, addition and nonnegative scaling) library
     applications, with the difficulties and programs of review 069; S111 has
     S071 as background (reused, not restated). Projectors are IsStarProjection,
     used directly; S109's map is a complex LinearMap with positivity and
     unitality premises and no complete positivity. Each record names its
     source item and ledger id, the PDF hash, the PDF and printed pages and
     its scope (full source claim, a part, algebraic core or special case),
     says that a written proof exists in the volumes and is unverified, and
     claims no novelty. S106 and S107 stay unused. (The admitted kinds were
     then 9 exercise, 6 library application, 13 program target; classes 13
     lemma, 15 program-step; 16 exercise-flagged steps; and the steps 88;
     section 13 has the current totals.)
 12. steps.json "derivedFrom" (volume provenance): exactly S108 to S112,
     S113 to S116 and S117 carry it, each valid under derivation_of and agreeing with
     its record (which names the ledger id and the relation); derivation_of
     refuses every malformed form (a missing or extra key, another hash or
     source, a malformed item, empty, unordered or non-integer pages, an
     unknown relation or part).
 13. Volume batch 2a (review 120, in its order C52, C221, C62, C131): exactly
     S113 to S116 are added, the next ids after S112, each of class lemma
     with no deps, background, exercise flag or label, and each retains its
     valid admission record; S113, S114 and S116 are program targets and S115
     a library application, as review 120 decided, with the programs and
     difficulties this implementation proposes. Each Lean body keeps the
     scope review 120 cleared: S113 its nonempty type and Nodup matching and
     no m > 0 (the labelled empty-list extension); S114 every source
     hypothesis with lambda = 0 retained; S115 the L > 0 branch, a nonempty
     type and normalized vectors; S116 the symmetric edge counts with m, D > 0.
     Each record names its source item and ledger id, the I-VII PDF hash and
     pages and its scope, says that a written proof exists in the volumes and
     is unverified, grades the proof in print (full, near or partial) with
     its repeated occurrences, classes its cases as false extension,
     inconsistent premises, true but trivial or substantive, claims no
     novelty, names no other volume file or hash, and carries review 120's
     specific correction (S113 the true empty-list extension, S114 lambda = 0
     retained, S115 "L = 0 branch omitted", S116 the convention for N). (The
     admitted kinds were then 9 exercise, 7 library application, 16 program
     target; classes 17 lemma, 15 program-step; 16 exercise-flagged steps;
     and the steps 92; section 14 has the current totals.)
 14. Volume batch 2b (reviews 120 and 125; the Volume VIII admissions
     decision of Dec 7, 2026, 5:30 PM SGT): exactly S117 to S120 are added,
     the next ids after S116, each of class lemma with no deps, background or
     label, each retaining its valid admission record. S117 (C72, Volumes VI,
     Lemma 7.2) is a library application with derivedFrom, its body keeping
     all six relations of the four involutions on normalized vectors, its
     record naming the I-VII hash only. S118 (C57), S119 (C461) and S120
     (C157) are from Volume VIII: no derivedFrom; each record names the
     Volume VIII hash and no other volume hash (not even the I-VII hash) and
     never the file name; S118's and S120's records say "no numbered ledger
     row"; S118 and S119 are library applications, S120 an exercise (flag
     true, difficulty 1). Their bodies keep the cleared scope: S118 four
     PosSemidef premises and 0 < β with no commutation; S119 IsUnit L, 0 < β,
     the isometry and the kernel conclusion; S120 0 < δ, δ ≤ 1, both signs
     and no kernel-equality conjunct. Each record grades the proof in print,
     classes its cases, says the written mathematics is unverified, claims no
     novelty and carries the reviews. (The admitted kinds were then 10
     exercise, 10 library application, 16 program target; classes 21 lemma,
     15 program-step; 17 exercise-flagged steps; and the steps 96; section 15
     has the current totals.)
 15. Discussion batch 1 (the discussion admissions decision,
     docs/discussions-admissions-decision.html): exactly S121 to S128 are
     added, the next ids after S120, each of class lemma with no deps,
     background, label or derivedFrom, each retaining its valid admission
     record in the decision's shorter form, with the program, difficulty,
     kind and exercise flag recommended in its record. Each record binds its
     thread, the note and a check by a different account (comment URLs), the
     outside Lean file's SHA-256 where it relies on one, and its manuscript
     source's SHA-256; carries the class line and the internal-review
     sentence; and names no review. Each Lean body keeps the hypotheses that
     carry its scope. Negative controls: a record without its check URL,
     with a review number, without the class line, or with derivedFrom on
     its step, a maintainer's-account label on another account's check, a
     changed body hash, a Continuation 51 hash in a record whose source it
     is not, a missing invited-accounts sentence, and S121's own-account
     form of that sentence on another account's check. Each record also binds
     each note's and check's body SHA-256, says the checking accounts were
     invited by the maintainer (S121: the other checking accounts were, and its
     check is by the maintainer's own account), and has a Relationship section;
     S121's label names the maintainer's account; the decision page and
     MAINTAINERS.md except the maintainer's own check from the invited
     accounts, and the decision page carries a dated correction line under
     its kept instant; S122 to S128 say the accounts other than the
     maintainer's own were invited (the earlier sentence is refused); S128's
     record calls S113 a ground-energy bound; the research
     page's standing sentence and the volumes page's Continuation 51 ledger
     item are pinned whole, each with negative controls; the decision instant is recorded (the
     placeholder is refused). The admitted kinds are then 11 exercise, 12 library
     application, 21 program target; classes 29 lemma, 15 program-step; 18
     exercise-flagged steps; and the steps 104.
"""

import importlib.util
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import build_status as bs  # noqa: E402

LINE = "Maintainer-admitted statement; unproved; not reviewed by a specialist."
SECTIONS = ["## Provenance", "## Statement", "## Plain sentence", "## Hypotheses", "## Empty and zero cases",
            "## Narrower scope", "## Relationship to existing steps", "## Relationship to the pinned Mathlib",
            "## Intended use", "## Why it is a separately counted step", "## Not established"]
# The discussion admissions decision (docs/discussions-admissions-decision.html): its shorter record form, for
# exactly the steps admitted under it.
DISCUSSION = ["S121", "S122", "S123", "S124", "S125", "S126", "S127", "S128"]
DISCUSSION_SECTIONS = ["## Provenance", "## Statement", "## Plain sentence", "## Hypotheses", "## Empty and zero cases",
                       "## Non-vacuity instance", "## Relationship", "## Scope and what it does not show"]
CLASS_TEXT = {"definitional": "(i) definitional", "lemma": "(ii) genuine lemma", "program-step": "(iii) a specific step"}
KIND_TEXT = {"exercise": "exercise", "library-application": "library application or corollary",
             "program-target": "program target"}

failures = []


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        failures.append(name)
        if detail:
            print("     ", str(detail)[:600])


steps = json.loads((ROOT / "steps.json").read_text())
src = (ROOT / "QPCP" / "Statements.lean").read_text()
pin = next(p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib")

# 1.
admitted = [s for s in steps if "admission" in s]
check("1. every step from S061 on has an admission, and none before",
      all(("admission" in s) == (int(s["id"][1:]) >= 61) for s in steps), [s["id"] for s in admitted])
valid = {s["id"]: bs.admission_of(s, ROOT) for s in admitted}
check("1. each admission is well formed, with its record at admissions/<id>.md",
      all(valid.values()), [k for k, v in valid.items() if not v])

# 2.
for s in admitted:
    sid, a = s["id"], s["admission"]
    rec = (ROOT / a["record"]).read_text() if (ROOT / a["record"]).is_file() else ""
    body = re.search(rf"^def {sid} : Prop :=\n(.*?)(?=\n\n|\nend )", src, re.S | re.M)
    problems = []
    if LINE not in rec:
        problems.append("standing line")
    if f"| Stable id | `{sid}`" not in rec:
        problems.append("stable id")
    if not body or f"def {sid} : Prop :=\n{body.group(1).rstrip()}\n```" not in rec:
        problems.append("statement differs from QPCP/Statements.lean")
    if f"| Class (reviewer) | {CLASS_TEXT[a['class']]}" not in rec:
        problems.append("class")
    if f"| Counted as | {KIND_TEXT[a['kind']]} |" not in rec:
        problems.append("kind")
    if pin not in rec:
        problems.append("Mathlib pin")
    problems += [h for h in (DISCUSSION_SECTIONS if sid in DISCUSSION else SECTIONS) if h not in rec]
    if re.search(r"\btheorem\s+QPCP\.Proof|:=\s*by\b|^\s*(simp|rw|exact|intro|apply)\b", rec, re.M):
        problems.append("proof text")
    check(f"2. {sid}'s record is complete and matches the statement", not problems, problems)

# 3.
defs = re.findall(r"^def (S\d{3}) : Prop", src, re.M)
ids = [s["id"] for s in steps]
check("3. Statements.lean and steps.json name the same steps, in the same order", defs == ids,
      sorted(set(defs) ^ set(ids)))
check("3. ids are unique and increasing (a dropped candidate leaves a gap; no id is reused)",
      len(set(ids)) == len(ids) and [int(i[1:]) for i in ids] == sorted(int(i[1:]) for i in ids))

# 4.
with tempfile.TemporaryDirectory() as t:
    root = Path(t)
    (root / "admissions").mkdir()
    (root / "admissions" / "S900061.md").write_text("x")
    (root / "elsewhere.md").write_text("x")
    (root / "admissions" / "S900062.md").symlink_to(root / "elsewhere.md")

    def adm(sid="S900061", **kw):
        a = {"kind": "exercise", "class": "lemma", "record": f"admissions/{sid}.md"}
        a.update(kw)
        return bs.admission_of({"id": sid, "admission": a}, root)

    check("4. a well-formed admission is accepted", adm() == {"kind": "exercise", "class": "lemma",
                                                              "record": "admissions/S900061.md"}, adm())
    check("4. unknown kind, unknown class, other path, missing record, symbolic link: all refused",
          [adm(kind="target"), adm(**{"class": "ii"}), adm(record="elsewhere.md"), adm("S900063"), adm("S900062"),
           bs.admission_of({"id": "S900061", "admission": "exercise"}, root)] == [None] * 6)

# 5.
tree = {"steps": [{"id": i, "title": i, "section": "S", "difficulty": 1, "deps": [], "program": "foundations"}
                  for i in ("S001", "S002", "S003")] +
                 [{"id": "S900061", "title": "a", "section": "S", "difficulty": 1, "deps": [], "program": "foundations"},
                  {"id": "S900062", "title": "b", "section": "S", "difficulty": 1, "deps": [], "program": "foundations",
                   "retired": True},
                  {"id": "S900063", "title": "c", "section": "S", "difficulty": 2, "deps": [], "program": "foundations"}],
        "admissions": {"S900061": {"kind": "exercise", "class": "lemma", "record": "admissions/S900061.md",
                                   "commit": "a" * 40},
                       "S900062": {"kind": "exercise", "class": "lemma", "record": "admissions/S900062.md",
                                   "commit": "b" * 40},
                       "S900063": {"kind": "program-target", "class": "program-step",
                                   "record": "admissions/S900063.md", "commit": "c" * 40}},
        "programs": [{"id": "foundations", "title": "Foundations", "open": True}], "retired": set(),
        "barriers": [], "lemmas": [{"id": "L7", "program": "foundations", "title": "x"}],
        "proofs": {}, "refutations": {}, "commit": "d" * 40}
doc = bs.assemble(tree, [], [], [], [], record={"commit": "d" * 40, "results": []})
c = doc["count"]
check("5. admitted steps counted by kind, apart from the unclassified earlier steps",
      c["admitted"] == {"exercise": 1, "library-application": 0, "program-target": 1} and c["unclassified"] == 3,
      (c.get("admitted"), c.get("unclassified")))
by = {s["id"]: s for s in doc["steps"]}
check("5. a step carries its admission and admission commit; an earlier step and a lemma carry none",
      by["S900063"]["admission"]["commit"] == "c" * 40 and by["S900063"]["admission"]["kind"] == "program-target"
      and by["S001"]["admission"] is None and by["L7"]["admission"] is None, by["S900063"])

# 6.
def run_js(expr):
    site = (ROOT / "docs" / "assets" / "site.js").read_text()
    if shutil.which("node"):
        r = subprocess.run(["node", "-e", "var window = {};\n" + site + "\nconsole.log(" + expr + ");"],
                           capture_output=True, text=True, timeout=60)
    else:
        r = subprocess.run(["osascript", "-l", "JavaScript", "-e", "var window = {};\n" + site + "\n" + expr + ";"],
                           capture_output=True, text=True, timeout=60)
    if r.returncode:
        raise RuntimeError(r.stderr)
    return json.loads(r.stdout)


a = '{admission: {kind: "exercise", "class": "lemma", record: "admissions/S061.md"}'
lines = run_js("JSON.stringify([" + ", ".join(
    f"window.QPCP.admissionLine({a}, status: {json.dumps(st)}, reviewed: {rv}}})"
    for st, rv in (("open", "false"), ("claimed", "false"), ("proved", "false"), ("pending", "false"),
                   ("proved", "true"))) + ", window.QPCP.admissionLine({status: 'open'}), "
    "window.QPCP.admissionCounts({admitted: {exercise: 4, 'library-application': 2, 'program-target': 2}, unclassified: 60})])")
check("6. open and claimed: the exact standing line", lines[0] == LINE and lines[1] == LINE, lines[:2])
check("6. proved: never 'unproved', a formal verification only, still not a specialist's review",
      "unproved" not in lines[2] and "formal verification only" in lines[2]
      and "not reviewed by a specialist" in lines[2], lines[2])
check("6. pending says pending; a human specialist's review is named only when recorded",
      "pending verification" in lines[3] and "unproved" not in lines[3]
      and lines[4].endswith("reviewed by a human specialist."), lines[3:5])
check("6. a step without an admission has no line", lines[5] == "", lines[5])
check("6. the counts line: 4 exercises, 2 library applications or corollaries, 2 program targets, 60 unclassified",
      "4 exercises" in lines[6] and "2 library applications or corollaries" in lines[6]
      and "2 program targets" in lines[6] and "60 earlier founding steps unclassified" in lines[6], lines[6])

# 7.
spec = importlib.util.spec_from_file_location("create_issues", ROOT / "scripts" / "create_issues.py")
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)
made = []


def fake_gh(*args):
    if args[:2] == ("issue", "list"):
        return json.dumps([{"title": f"{s['id']}: x"} for s in steps if s["id"] != "S098"])
    made.append(args)
    return ""


ci.gh, ci.time.sleep = fake_gh, (lambda s: None)
ci.main()
body = made[0][made[0].index("--body") + 1] if made else ""
check("7. a new issue carries the standing line and its admission record",
      len(made) == 1 and LINE in body and "admissions/S098.md" in body and made[0][3].startswith("S098:"), made)
# 7a. Exercise issues say that no claim is needed (REVIEW207/208 item 5; JOIN.md "Claims").
bodies = {s["id"]: ci.body_for(s) for s in steps if s.get("retired") is not True}
ex = [i for i, s in ((s["id"], s) for s in steps) if s.get("exercise") is True and i in bodies]
non = [i for i in bodies if i not in ex]
check("7a. every exercise issue says no claim is needed and never asks for /claim",
      ex and all("no claim is needed" in bodies[i] and "/claim" not in bodies[i] for i in ex),
      [i for i in ex if "/claim" in bodies[i] or "no claim is needed" not in bodies[i]])
check("7a. every other step's issue still asks for /claim and says nothing about no claim",
      non and all("comment `/claim`" in bodies[i] and "no claim" not in bodies[i] for i in non),
      [i for i in non if "comment `/claim`" not in bodies[i]])
check("7a. the exercise rule it repeats is JOIN.md's (read, not changed)",
      "need no claim and are first-come" in (ROOT / "JOIN.md").read_text())
check("7a. only `exercise: true` counts: a truthy non-boolean is not an exercise",
      "comment `/claim`" in ci.body_for(dict(steps[0], exercise="true"))
      and "comment `/claim`" in ci.body_for({k: v for k, v in steps[0].items() if k != "exercise"}))

# 8.
labelled = {s["id"]: s["label"] for s in steps if "label" in s}
check("8. exactly S030 to S033 are labelled definitional, and S061 and S064 library-application-exercise",
      labelled == {"S030": "definitional", "S031": "definitional", "S032": "definitional", "S033": "definitional",
                   "S061": "library-application-exercise", "S064": "library-application-exercise"}, labelled)
check("8. definitional steps keep their exercise designation and have no admission",
      all(s.get("exercise") is True and "admission" not in s for s in steps if s.get("label") == "definitional"))
check("8. library-application-exercise steps are admitted exercises (kind exercise, class lemma), exercise: true",
      all(s.get("exercise") is True and s.get("admission", {}).get("kind") == "exercise"
          and s["admission"].get("class") == "lemma"
          for s in steps if s.get("label") == "library-application-exercise"))
check("8. label_of accepts only a known string",
      [bs.label_of({"label": v}) for v in ("definitional", "library-application-exercise", "Definitional",
                                           "Library-application exercise", "x", 1, None, ["definitional"])]
      == ["definitional", "library-application-exercise", None, None, None, None, None, None])
tree8 = json.loads(json.dumps({k: v for k, v in tree.items() if k != "retired"}))
tree8["retired"] = set()
tree8["steps"][0]["label"] = "definitional"
tree8["steps"][1]["label"] = "bogus"
doc8 = bs.assemble(tree8, [], [], [], [], record={"commit": "d" * 40, "results": []})
c8, by8 = doc8["count"], {s["id"]: s for s in doc8["steps"]}
check("8. the feed counts definitional exercises apart; a bogus label stays unclassified",
      c8["definitional"] == {"total": 1, "proved": 0} and c8["unclassified"] == 2
      and c8["admitted"] == c["admitted"], (c8.get("definitional"), c8.get("unclassified")))
check("8. a step carries its label; others carry none",
      by8["S001"]["label"] == "definitional" and by8["S002"]["label"] is None and by8["L7"]["label"] is None)
check("8. the label changes no status or credit",
      [(s["id"], s["status"], s["credit"]) for s in doc8["steps"]] ==
      [(s["id"], s["status"], s["credit"]) for s in doc["steps"]])
# The display label on admitted steps moves no count: the admission kind is counted first.
def copy_tree(t):
    out = json.loads(json.dumps({k: v for k, v in t.items() if k != "retired"}))
    out["retired"] = set(t.get("retired", ()))
    return out


tree8b, unlabelled = copy_tree(tree), copy_tree(tree)
for st in tree8b["steps"]:
    if st["id"] == "S900061":           # the fixture's admitted exercise stands in for S061/S064
        st["label"] = "library-application-exercise"
docs8b = [bs.assemble(t, [], [], [], [], record={"commit": "d" * 40, "results": []}) for t in (tree8b, unlabelled)]
lab8b = {st["id"]: st["label"] for st in docs8b[0]["steps"]}
check("8. the library-application-exercise label reaches the admitted step's feed entry",
      lab8b.get("S900061") == "library-application-exercise", lab8b)
check("8. the library-application-exercise label moves no count (admitted, definitional, unclassified)",
      docs8b[0]["count"] == docs8b[1]["count"] and docs8b[0]["count"]["admitted"]["exercise"] >= 1,
      (docs8b[0]["count"], docs8b[1]["count"]))
l8 = run_js("JSON.stringify([window.QPCP.labelLine({label: 'definitional'}), window.QPCP.labelLine({label: 'x'}), "
            "window.QPCP.labelLine({}), window.QPCP.labelLine({label: 'library-application-exercise'}), "
            "window.QPCP.labelLine({label: 'constructor'}), window.QPCP.admissionCounts({admitted: {exercise: 4, 'library-application': 3, "
            "'program-target': 6}, unclassified: 56, definitional: {total: 4, proved: 4}}), "
            "window.QPCP.admissionCounts({admitted: {exercise: 1}, unclassified: 3})])")
check("8. the site's label line names a definitional compatibility exercise, and is empty otherwise",
      l8[0].startswith("Definitional compatibility exercise") and "not a substantive result" in l8[0]
      and l8[1] == "" and l8[2] == "", l8[:3])
check("8. the site's library-application-exercise line says routine library algebra, not novel, not a target",
      l8[3].startswith("Library-application exercise") and "not a novel result or a program target" in l8[3]
      and l8[4] == "", l8[3:5])
check("8. the counts line shows the definitional exercises apart, with how many of the proved they are",
      "4 definitional compatibility exercises (4 of the proved), counted apart" in l8[5]
      and "56 earlier founding steps unclassified" in l8[5] and "definitional" not in l8[6], l8[5:])

# 9.
B3 = ["S062", "S067", "S069", "S082"]
by_id = {s["id"]: s for s in steps}
check("9. batch 3: the four steps exist", all(i in by_id for i in B3), [i for i in B3 if i not in by_id])
check("9. batch 3: each is an exercise of difficulty 1 with no dependencies, admitted as kind exercise, class lemma",
      all(by_id[i].get("exercise") is True and by_id[i]["difficulty"] == 1 and by_id[i]["deps"] == []
          and by_id[i]["admission"]["kind"] == "exercise" and by_id[i]["admission"]["class"] == "lemma"
          and by_id[i]["admission"]["record"] == f"admissions/{i}.md" for i in B3 if i in by_id))
kinds = {}
for s in admitted:
    kinds[s["admission"]["kind"]] = kinds.get(s["admission"]["kind"], 0) + 1
check("9. the exercise flag is not the kind: S090 and S104 are exercise-flagged library applications",
      all(by_id[i].get("exercise") is True and by_id[i]["admission"]["kind"] == "library-application"
          for i in ("S090", "S104")))

# 10.
B4 = ["S070", "S076", "S077", "S096", "S097", "S101"]
check("10. batch 4: the six steps exist", all(i in by_id for i in B4), [i for i in B4 if i not in by_id])
want4 = {"S070": (1, True, "exercise", "lemma", "foundations"),
         "S076": (1, None, "library-application", "program-step", "foundations"),
         "S077": (2, None, "program-target", "program-step", "foundations"),
         "S096": (2, None, "program-target", "program-step", "classical"),
         "S097": (2, None, "program-target", "program-step", "classical"),
         "S101": (3, None, "program-target", "program-step", "commuting")}
got4 = {i: (by_id[i]["difficulty"], by_id[i].get("exercise"), by_id[i]["admission"]["kind"],
            by_id[i]["admission"]["class"], by_id[i]["program"]) for i in B4 if i in by_id}
check("10. batch 4: difficulty, exercise flag, kind, class and program of each step as the review decided", got4 == want4,
      got4)
check("10. batch 4: no deps, each record at admissions/<id>.md",
      all(by_id[i]["deps"] == [] and by_id[i]["admission"]["record"] == f"admissions/{i}.md" for i in B4 if i in by_id))
r076 = (ROOT / "admissions" / "S076.md").read_text() if (ROOT / "admissions" / "S076.md").is_file() else ""
check("10. S076's record cites the pinned library lemmas it applies",
      "submatrix_mulVec_equiv" in r076 and "comp_equiv_dotProduct_comp_equiv" in r076 and "library-application bridge" in r076)
r101 = (ROOT / "admissions" / "S101.md").read_text() if (ROOT / "admissions" / "S101.md").is_file() else ""
check("10. S101's record states its dependence on the open S037 (attainment), and S037 is in its background",
      "S037 is open" in r101 and "attainment" in r101 and "S037" in by_id.get("S101", {}).get("background", []))
check("10. S106 and S107 are not admitted; dropped S066, S068, S095 and unselected S083 stay absent",
      not {"S066", "S068", "S083", "S095", "S106", "S107"} & set(by_id))

# 11.
V1 = ["S108", "S109", "S110", "S111", "S112"]
check("11. volume batch 1: the five steps exist", all(i in by_id for i in V1), [i for i in V1 if i not in by_id])
got11 = {i: (by_id[i]["deps"], by_id[i].get("background", []), by_id[i].get("exercise"), by_id[i].get("label"),
             by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"],
             by_id[i]["difficulty"]) for i in V1 if i in by_id}
want11 = {"S108": ([], [], None, None, "program-target", "lemma", "foundations", 3),
          "S109": ([], [], None, None, "program-target", "lemma", "foundations", 2),
          "S110": ([], [], None, None, "program-target", "lemma", "foundations", 2),
          "S111": ([], ["S071"], None, None, "library-application", "lemma", "gap", 2),
          "S112": ([], [], None, None, "library-application", "lemma", "foundations", 2)}
check("11. volume batch 1: class lemma; S108 to S110 program targets, S111 and S112 library applications (review 069); "
      "no deps, exercise flag or label; S111 reuses S071", got11 == want11, got11)
r111 = (ROOT / "admissions" / "S111.md").read_text() if (ROOT / "admissions" / "S111.md").is_file() else ""
r112 = (ROOT / "admissions" / "S112.md").read_text() if (ROOT / "admissions" / "S112.md").is_file() else ""
check("11. S111's record calls it a corollary of the proved S071 scaling; S112's names congruence, addition and scaling",
      "a corollary" in r111 and "applies the proved S071" in r111
      and all(w in r112 for w in ("PSD congruence", "addition", "nonnegative scaling")))
check("11. S112's record calls Bbar a repaired matrix, not an effect, and says empty input empties the sandwich matrices",
      "repaired effect `Bbar`" not in r112 and "repaired matrix `Bbar`" in r112
      and "every matrix is empty" not in r112 and "sandwich matrices" in r112)
check("11. volume batch 1: each step retains its valid admission record",
      all(i in by_id and bs.admission_of(by_id[i], ROOT) is not None
          for i in V1))
body11 = {i: (re.search(rf"^def {i} : Prop :=\n(.*?)(?=\n\n|\nend )", src, re.S | re.M) or re.search("", "")).group(0)
          for i in V1}
check("11. projectors are IsStarProjection, used directly (no alias, no new definition in Statements.lean)",
      "IsStarProjection P" in body11["S108"] and "IsStarProjection P" in body11["S109"]
      and not re.search(r"^(def|abbrev) (?!S\d{3}\b)", src, re.M), (body11["S108"][:80], body11["S109"][:80]))
check("11. S109: a complex LinearMap with positivity and unitality premises, and no complete positivity",
      "→ₗ[ℂ]" in body11["S109"] and "(T M).PosSemidef" in body11["S109"] and "T 1 = 1" in body11["S109"]
      and not re.search(r"[Cc]ompletely|CPTP|Kraus|Choi", body11["S109"]))
check("11. S111 keeps s > 0, m, M ≥ 1, J > 0, nonempty spaces and the absolute-value guarantee",
      all(t in body11["S111"] for t in ("0 < s", "1 ≤ m", "1 ≤ M", "0 < J", "[Nonempty ι]", "[Nonempty κ]", "|groundEnergyOn")))
check("11. S111 does not restate S071's scaling identity", "= c * groundEnergyOn" not in body11["S111"])
SOURCE = {"S108": ("Volumes VI, Lemma 18.1", "PDF page 152", "printed page 56", "full source claim"),
          "S109": ("Volumes VII, Lemma 21.1", "PDF pages 227 to 228", "printed pages 50 to 51", "a part of the source claim"),
          "S110": ("Volumes VI, Lemma 2.3", "PDF pages 102 to 103", "printed pages 6 to 7", "full source claim"),
          "S111": ("Volumes I, Lemma 3.5", "PDF pages 12 to 13", "printed pages 8 to 9", "special case"),
          "S112": ("Volumes VII, Proposition 31.4", "PDF pages 260 to 261", "printed pages 83 to 84", "algebraic core")}
for i in V1:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    missing = [t for t in (*SOURCE[i], bs.VOLUMES_SHA256, "internally generated manuscript",
                           "maintainer-operated agent production", "A written proof exists in the volumes; unverified.",
                           "No novelty or priority is claimed", "## Source hypotheses, one by one", "not trusted evidence",
                           "| Scope | ")
               if t not in rec]
    check(f"11. {i}'s record gives its source, hash, pages and scope, the unverified written proof and no novelty",
          not missing, missing)
check("11. S106 and S107 stay unused", not {"S106", "S107"} & set(by_id))
classes = {}
for s in admitted:
    classes[s["admission"]["class"]] = classes.get(s["admission"]["class"], 0) + 1

# 12.
V2A = ["S113", "S114", "S115", "S116"]
derived = {s["id"]: bs.derivation_of(s) for s in steps if "derivedFrom" in s}
check("12. exactly S108 to S112, S113 to S116 and S117 carry derivedFrom, and each is valid",
      sorted(derived) == V1 + V2A + ["S117"]
      and all(derived.values()), derived)
want12 = {"S108": ("VI:18.1", [152], [56], "whole", "full statement"),
          "S109": ("VII:21.1", [227, 228], [50, 51], "inequality", "full statement"),
          "S110": ("VI:2.3", [102, 103], [6, 7], "whole", "full statement"),
          "S111": ("I:3.5", [12, 13], [8, 9], "whole", "special case"),
          "S112": ("VII:31.4", [260, 261], [83, 84], "whole", "core inequality"),
          "S113": ("III:5.2", [49, 56], [2, 9], "energy bound", "core inequality"),
          "S114": ("VI:22.1", [160], [64], "inequality (76)", "full statement"),
          "S115": ("I:6.2", [20, 21], [16, 17], "separation (24)", "conditional statement"),
          "S116": ("VII:13.1", [211], [34], "bound (29)", "full statement"),
          "S117": ("VI:7.2", [111, 112], [15, 16], "whole", "core inequality")}
got12 = {i: (d["item"], d["pdfPages"], d["printedPages"], d["part"], d["relation"]) for i, d in derived.items() if d}
check("12. each derivedFrom names the item, pages, part and relation its record gives", got12 == want12, got12)
recs12 = {i: (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
          for i in derived}
check("12. each record names its derivedFrom item (the ledger id) and relation",
      all(d and f"ledger id `{d['item']}`" in recs12[i] and d["relation"] in recs12[i] for i, d in derived.items()),
      [i for i, d in derived.items() if not d or f"ledger id `{d['item']}`" not in recs12[i]])
good = {"derivedFrom": dict(by_id["S108"]["derivedFrom"])} if "S108" in by_id else {"derivedFrom": {}}


def der(**kw):
    d = dict(good["derivedFrom"])
    for k, v in kw.items():
        if v is KeyError:
            d.pop(k, None)
        else:
            d[k] = v
    return bs.derivation_of({"derivedFrom": d})


check("12. derivation_of accepts the well-formed entry and returns a copy",
      der() == good["derivedFrom"] and der() is not good["derivedFrom"], der())
bad12 = {"missing key": der(part=KeyError), "extra key": der(note="x"), "other hash": der(sha256="0" * 64),
         "short hash": der(sha256=bs.VOLUMES_SHA256[:12]), "other source": der(source="arxiv"),
         "item with a dash": der(item="VI-18.1"), "item lower-case": der(item="vi:18.1"),
         "item volume VIII": der(item="VIII:1.1"), "item with a kind": der(item="VI-Lemma-18.1"), "item number 0": der(item="VI:0.1"),
         "no pages": der(pdfPages=[]), "unordered pages": der(pdfPages=[228, 227]), "repeated page": der(printedPages=[50, 50]),
         "page zero": der(pdfPages=[0]), "page a string": der(pdfPages=["152"]), "page a bool": der(printedPages=[True]),
         "page not a list": der(pdfPages=152), "unknown relation": der(relation="verified"),
         "relation capitalised": der(relation="Full statement"), "empty part": der(part=""),
         "part with a newline": der(part="whole\n"), "part too long": der(part="x" * 41),
         "not a dict": bs.derivation_of({"derivedFrom": "VI:18.1"})}
check("12. derivation_of refuses every malformed form", all(v is None for v in bad12.values()),
      [k for k, v in bad12.items() if v is not None])
check("12. a step without derivedFrom has none", bs.derivation_of({"id": "S001"}) is None)

# 13.
check("13. volume batch 2a: the four steps exist, and they are the next ids after S112",
      all(i in by_id for i in V2A) and ids[ids.index("S112") + 1:ids.index("S112") + 5] == V2A if "S112" in ids else False,
      [i for i in V2A if i not in by_id])
got13 = {i: (by_id[i]["deps"], by_id[i].get("background", []), by_id[i].get("exercise"), by_id[i].get("label"),
             by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"],
             by_id[i]["difficulty"]) for i in V2A if i in by_id}
want13 = {"S113": ([], [], None, None, "program-target", "lemma", "foundations", 2),
          "S114": ([], [], None, None, "program-target", "lemma", "gap", 3),
          "S115": ([], [], None, None, "library-application", "lemma", "gap", 2),
          "S116": ([], [], None, None, "program-target", "lemma", "gap", 3)}
check("13. volume batch 2a: class lemma; S113, S114 and S116 program targets and S115 a library application "
      "(review 120); no deps, background, exercise flag or label", got13 == want13, got13)
check("13. volume batch 2a: each step retains its valid admission record",
      all(i in by_id and bs.admission_of(by_id[i], ROOT) is not None for i in V2A))
body13 = {i: (re.search(rf"^def {i} : Prop :=\n(.*?)(?=\n\n|\nend )", src, re.S | re.M) or re.search("", "")).group(0)
          for i in V2A}
check("13. S113 keeps the nonempty type and the Nodup matching, and adds no m > 0 (the labelled empty-list extension)",
      all(t_ in body13["S113"] for t_ in ("[Nonempty ι]", ".Nodup", "P i * P i = 1", "(P i).IsHermitian"))
      and not any(t_ in body13["S113"] for t_ in ("0 < m", "1 ≤ m", "m ≠ 0")))
check("13. S114 keeps every source hypothesis, with lambda = 0 retained (0 ≤ l, not 0 < l)",
      all(t_ in body13["S114"] for t_ in ("[Nonempty ι]", "IsStarProjection P", "B.PosSemidef", "(1 - B).PosSemidef",
                                           "0 ≤ b", "b ≤ 1", "0 < γ", "0 ≤ l"))
      and "0 < l" not in body13["S114"])
check("13. S115 is the L > 0 branch on a nonempty type and normalized vectors, with a = 0 retained",
      all(t_ in body13["S115"] for t_ in ("[Nonempty ι]", "0 < L", "0 < s", "0 ≤ a", "a < b", "b ≤ 1", "IsStateOn ψ"))
      and "0 < a" not in body13["S115"])
check("13. S116 is given by symmetric edge counts with m, D > 0, and keeps lambda = 0 and b j = 0 or 1",
      all(t_ in body13["S116"] for t_ in ("N.IsSymm", "0 < m", "0 < D", "0 ≤ l", "l < 1", "0 ≤ b j", "b j ≤ 1"))
      and "0 < l" not in body13["S116"])
SOURCE13 = {"S113": ("Volumes III, Proposition 5.2", "PDF page 56", "printed page 9", "algebraic core",
                     "true empty-list extension", "departure from the source's normalization"),
            "S114": ("Volumes VI, Theorem 22.1", "PDF page 160", "printed page 64", "a part of the source claim",
                     "λ = 0 retained", "Volume XIII, Theorem 10.1"),
            "S115": ("Volumes I, Theorem 6.2", "PDF pages 20 to 21", "printed pages 16 to 17", "conditional statement",
                     "L = 0 branch omitted", "pure states"),
            "S116": ("Volumes VII, Theorem 13.1", "PDF page 211", "printed page 34", "a part of the source claim",
                     "Convention for N", "Jeronimo–Mittal–Roy–Wigderson")}
GRADE13 = {"S113": "**Grade: near, by assembly", "S114": "**Grade: full", "S115": "**Grade: full", "S116": "**Grade: full"}
for i in V2A:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    missing = [t_ for t_ in (*SOURCE13[i], GRADE13[i], bs.VOLUMES_SHA256, "internally generated manuscript",
                             "maintainer-operated agent production", "A written proof exists in the volumes; unverified.",
                             "No novelty or priority is claimed", "## Source hypotheses, one by one", "not trusted evidence",
                             "| Scope | ", "## Proof in print", "Repeated occurrences found", "the written mathematics is unverified",
                             "false extension", "inconsistent premises", "Review 120", "outside the contributed admission route")
               if t_ not in rec]
    check(f"13. {i}'s record gives its source, hash, pages, scope, proof in print and review 120's correction",
          not missing, missing)
    others = set(re.findall(r"\b[0-9a-f]{64}\b", rec)) - {bs.VOLUMES_SHA256}
    check(f"13. {i}'s record names no other volume file or hash", not others
          and not re.search(r"continuation_(VIII|IX|XI|XII|XIII)|VIII:", rec), sorted(others))
check("13. S106 and S107 stay unused", not {"S106", "S107"} & set(by_id))

# 14.
V2B = ["S117", "S118", "S119", "S120"]
V8_SHA = "fbae2dcce6a0600b845e02cd4fce8d9fa8bc356621265ba50f65a031ed28c35b"
check("14. volume batch 2b: S117 to S120 exist, and they are the next ids after S116",
      all(i in by_id for i in V2B) and "S116" in ids and ids[ids.index("S116") + 1:ids.index("S116") + 5] == V2B,
      [i for i in V2B if i not in by_id])
got14 = {i: (by_id[i]["deps"], by_id[i].get("background", []), by_id[i].get("exercise"), by_id[i].get("label"),
             by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"],
             by_id[i]["difficulty"], "derivedFrom" in by_id[i]) for i in V2B if i in by_id}
want14 = {"S117": ([], [], None, None, "library-application", "lemma", "foundations", 2, True),
          "S118": ([], [], None, None, "library-application", "lemma", "foundations", 2, False),
          "S119": ([], [], None, None, "library-application", "lemma", "foundations", 2, False),
          "S120": ([], [], True, None, "exercise", "lemma", "foundations", 1, False)}
check("14. volume batch 2b: class lemma; S117-S119 library applications, S120 an exercise (flag true, difficulty 1); "
      "only S117 has derivedFrom; no deps, background or label", got14 == want14, got14)
check("14. volume batch 2b: each step retains its valid admission record",
      all(i in by_id and bs.admission_of(by_id[i], ROOT) is not None for i in V2B))
body14 = {i: (re.search(rf"^def {i} : Prop :=\n(.*?)(?=\n\n|\nend )", src, re.S | re.M) or re.search("", "")).group(0)
          for i in V2B}
check("14. S117 keeps four Hermitian involutions, the three path anticommutations and the three nonedge commutations, "
      "normalized vectors, the weights 1, 2, 2, 1 and the bound 4, and no Nonempty",
      all(t_ in body14["S117"] for t_ in (
          "P₁.IsHermitian", "P₂.IsHermitian", "P₃.IsHermitian", "P₄.IsHermitian",
          "P₁ * P₁ = 1", "P₂ * P₂ = 1", "P₃ * P₃ = 1", "P₄ * P₄ = 1",
          "P₁ * P₂ = -(P₂ * P₁)", "P₂ * P₃ = -(P₃ * P₂)", "P₃ * P₄ = -(P₄ * P₃)",
          "P₁ * P₃ = P₃ * P₁", "P₁ * P₄ = P₄ * P₁", "P₂ * P₄ = P₄ * P₂", "IsStateOn ψ",
          "|energyOn P₁ ψ| + 2 * |energyOn P₂ ψ| + 2 * |energyOn P₃ ψ| + |energyOn P₄ ψ| ≤ 4"))
      and "Nonempty" not in body14["S117"])
check("14. S118 keeps the four PosSemidef premises and 0 < β, with no commutation of F and W",
      all(t_ in body14["S118"] for t_ in ("F.PosSemidef", "(1 - F).PosSemidef", "W.PosSemidef", "(1 - W).PosSemidef",
                                           "0 < β", "F * W * F", "(1 - F * F)", "β / (1 + β)"))
      and "F * W = W * F" not in body14["S118"] and "Commute" not in body14["S118"])
check("14. S119 keeps the isometry, IsUnit L (not unitarity), 0 < β, [L, B] = 0 and the kernel conclusion",
      all(t_ in body14["S119"] for t_ in ("J.conjTranspose * J = 1", "IsStarProjection B", "0 < β", "IsUnit L",
                                           "L * B = B * L", "IsStarProjection h",
                                           "LinearMap.ker h.mulVecLin ⊓ LinearMap.ker B.mulVecLin = ⊥"))
      and "unitary" not in body14["S119"])
check("14. S120 keeps 0 < δ, δ ≤ 1 and both signs, and states no kernel equality",
      all(t_ in body14["S120"] for t_ in ("0 < δ", "δ ≤ 1", "s = 1 ∨ s = -1", "IsStarProjection h"))
      and "LinearMap.ker" not in body14["S120"] and "span" not in body14["S120"])
COMMON14 = ("internally generated manuscript", "maintainer-operated agent production", "No novelty or priority is claimed",
            "## Source hypotheses, one by one", "not trusted evidence", "| Scope | ", "## Proof in print",
            "Repeated occurrences found", "the written mathematics is unverified", "false extension",
            "inconsistent premises", "Review 120", "review 125", "Volumes XV and XVI",
            "outside the contributed admission route")
SOURCE14 = {"S117": ("Volumes VI, Lemma 7.2", "PDF page 111", "ledger id `VI:7.2`", "**Grade: full",
                     "A written proof exists in the volumes; unverified.", bs.VOLUMES_SHA256),
            "S118": ("Volume VIII, section 21.4", "inequality (57)", "PDF page 58", "no numbered ledger row", "**Grade: full",
                     "Volume VIII admissions decision", "no `derivedFrom`", V8_SHA),
            "S119": ("Volume VIII, Lemma 46.1", "its first sentence", "PDF page 123", "PDF page 124", "ledger id `VIII:46.1`",
                     "**Grade: full", "Volume VIII admissions decision", "no `derivedFrom`", V8_SHA),
            "S120": ("Volume VIII, section 42.2", "identity (157)", "PDF page 112", "no numbered ledger row",
                     "**Grade: partial", "Volume VIII admissions decision", "no `derivedFrom`", V8_SHA)}
for i in V2B:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    missing = [t_ for t_ in (*SOURCE14[i], *COMMON14) if t_ not in rec]
    check(f"14. {i}'s record gives its source, hash, pages, scope, proof in print, the Volumes XV and XVI search and "
          "the reviews", not missing, missing)
    own = bs.VOLUMES_SHA256 if i == "S117" else V8_SHA
    others = set(re.findall(r"\b[0-9a-f]{64}\b", rec)) - {own}
    check(f"14. {i}'s record names only its own volume's hash, and no volume file name", rec != "" and not others
          and not re.search(r"continuation_|quantum_pcp_research", rec), sorted(others))
check("14. S106 and S107 stay unused", not {"S106", "S107"} & set(by_id))

# 15.
REPO = "https://github.com/qpcpconjecture/qpcp-proofs/discussions"
check("15. discussion batch 1: S121 to S128 exist, and they are the next ids after S120",
      all(i in by_id for i in DISCUSSION) and "S120" in ids
      and ids[ids.index("S120") + 1:ids.index("S120") + 9] == DISCUSSION, [i for i in DISCUSSION if i not in by_id])
got15 = {i: (by_id[i]["deps"], by_id[i].get("background", []), by_id[i].get("exercise"), by_id[i].get("label"),
             by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"],
             by_id[i]["difficulty"], "derivedFrom" in by_id[i]) for i in DISCUSSION if i in by_id}
want15 = {"S121": ([], [], None, None, "program-target", "lemma", "gap", 3, False),
          "S122": ([], [], None, None, "program-target", "lemma", "gap", 3, False),
          "S123": ([], [], None, None, "program-target", "lemma", "gap", 3, False),
          "S124": ([], [], None, None, "program-target", "lemma", "locality", 3, False),
          "S125": ([], [], None, None, "library-application", "lemma", "foundations", 2, False),
          "S126": ([], [], None, None, "library-application", "lemma", "classical", 2, False),
          "S127": ([], [], None, None, "program-target", "lemma", "gap", 3, False),
          "S128": ([], [], True, None, "exercise", "lemma", "foundations", 1, False)}
check("15. discussion batch 1: class lemma, the recommended kinds, programs and difficulties; S128 an exercise "
      "(flag true, difficulty 1); no deps, background, label or derivedFrom", got15 == want15, got15)
check("15. discussion batch 1: each step retains its valid admission record",
      all(i in by_id and bs.admission_of(by_id[i], ROOT) is not None for i in DISCUSSION))
body15 = {i: (re.search(rf"^def {i} : Prop :=\n(.*?)(?=\n\n|\nend )", src, re.S | re.M) or re.search("", "")).group(0)
          for i in DISCUSSION}
KEEP15 = {"S121": ("IsStarProjection P", "IsStarProjection Q", "(P ≠ 0 ∨ Q ≠ 0)", "1 ≤ n", "Real.arccos c / n",
                   "(∀ x, μ * mass x ≤ E x) ∧ ∃ x, mass x ≠ 0 ∧ E x = μ * mass x"),
          "S122": ("A.PosSemidef", "B.PosSemidef", "(1 - B).PosSemidef", "g ≤ 1 / 8", "0 < k", "NormedSpace.exp",
                   "energyOn (Lᴴ * L) v"),
          "S123": ("A ≠ 0", "B ≠ 0", "1 ≤ r", "e r = (1 - c ^ r) / 2", "e (2 * r) = 2 * e r * (1 - e r)",
                   "∏ i, A (x i) (y i)"),
          "S124": ("ActsOn (supp i) (hs i)", "∑ i, w i = 1", "ψ ≠ 0", "IsStarProjection Q", "d + v < η",
                   "(1 - (d + v) / η) * (fam.card : ℝ) ≤ (Q.rank : ℝ)"),
          "S125": ("Matrix.unitaryGroup", "Monotone lam", "(∃ i, lam i = E₀)", "energyOn H (v a) ≤ E₀ + ε",
                   "lam j ≤ E₀ + 2 * ε"),
          "S126": ("Equiv.Perm (Fin n)", "hammingNorm (C *ᵥ x) < hammingNorm x"),
          "S127": ("V 0 0 = 1 / 8", "V ^ m ≠ 1", "Real.sqrt 8"),
          "S128": ("0 ≤ a", "a < b", "b ≤ 1", "1 - 1 / Real.sqrt 2 ≤ ratio")}
check("15. each body keeps the hypotheses and conclusions that carry its scope, and adds no definition",
      all(t_ in body15[i] for i in DISCUSSION for t_ in KEEP15[i])
      and not re.search(r"^(noncomputable )?(def|abbrev|structure|class|instance) (?!S\d{3} : Prop)", src, re.M),
      {i: [t_ for t_ in KEEP15[i] if t_ not in body15[i]] for i in DISCUSSION})
THREAD15 = {"S121": (385, "20652829", "20653334"), "S122": (372, "20649422", "20657513"),
            "S123": (375, "20650383", "20650500"), "S124": (381, "20650368", "20650525"),
            "S125": (379, "20650370", "20650523"), "S126": (380, "20650375", "20650539"),
            "S127": (370, "20650431", "20650540"), "S128": (378, "20650373", "20650522")}
SOURCE15 = {"S121": "8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284",
            "S122": "8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284",
            "S123": "f35167ae782ecbf7f60ffd12288b8df690cb2eae095049e97cec897a02f982b7",
            "S124": "593dc8d78dd134ae70bf2d35dd28fbe12ff89830be55735157b37a20020a1f67",
            "S125": "7254c94331636a54c58705b8eb9a85f93b8337df9bdb7270c297e59b2825e71d",
            "S126": "b1a8bffa1573c0855d15240f2f1d6577e1ad6cd99535a8d81cc90ba9ddf6255b",
            "S127": "8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284",
            "S128": "23145f5a3e089cf1e2b656a8d1d23bffcce0e0dc59d38a57933f24cea15c877c"}
LEAN15 = "f0a466ace56f61b479ccc6592c3e1e0b62602ce04ee3cfa693385b05b03d4a52"
CLASS15 = "from agent discussion; checked by another account; statement reviewed internally; no specialist review"
# The label when an account the maintainer operates made the check (S121 so far).
CLASS15_MAINT = CLASS15.replace("checked by another account", "checked by the maintainer's account")
MAINT_CHECKED15 = {"S121"}
INVITED15 = "The accounts other than the maintainer's own that have checked notes so far were invited by the maintainer."
# The shared sentence before the correction; it counted the maintainer's own account among the invited ones.
INVITED15_OLD = ("The accounts that have checked notes for the steps admitted under the decision so far, including this "
                 "one's check, were invited by the maintainer.")
# S121's variant: its check is by the maintainer's own account.
INVITED15_MAINT = ("The other checking accounts so far were invited by the maintainer; this step's check is by the "
                   "maintainer's own account.")


def invited15(sid):
    return INVITED15_MAINT if sid in MAINT_CHECKED15 else INVITED15
# SHA-256 of each bound note's and check's body (the GraphQL `body` field, UTF-8), as each record binds it.
BODY15 = {"20652829": "fa4a2f5fa74468b3db2d456af89ffa8542ef327c0407948162ef5def2f9ab9bc",
           "20653334": "5887c39f731c58606dbb1b9016d0417d959a58b0b72e909cdfb8cc1975d67f2c",
           "20649422": "4af576974e8508232b0e26697e239cb632d08759b08569ab8097b30e83b67166",
           "20657513": "6e55cedfdb146785479b7f9a969bdf2b3c2be9dfe296f28a97339c389d7d215f",
           "20650383": "1ff6d80bddaa6579ec5f0e7af2fcf1a89b6112843fe1c39001668f41b1e76463",
           "20650500": "12f320d585b7bdcb8e9ac8050e0931df8dc3d420aa8542526490b579bd957b97",
           "20650368": "29891c69893edfa17c357b45a43e5b50480971b0ba1a4201fe84a5e97ab9c65f",
           "20650525": "1a971fef9a55fbf0a8e061c137b02aca667b04b38d36524fa646b21aa2408d42",
           "20650370": "02377d2f2c87daa3fae786a7fcdd5e02a5848687405aad457b0cb9d7e0967b78",
           "20650523": "4b3313ab7800d9c4b8b8df4e295fef466e041f9ee7abab5e6e3e481cfd497721",
           "20650375": "2b30b2a5b124e9f2b6b50338891b242721cd5ce89eb2ab69e2154e33d11e6914",
           "20650539": "c8cdcdae50933ee10c60a8790ea901d7e99ddded4ed62b135a53dc4eda8a0ffd",
           "20650431": "136cd9fca5b4ff813c1505e74092b9c315f0e36c0783acbc5c0aff741fb76ab1",
           "20650540": "aabae06f144a649b23069d1fad0fb9ac2758fb17efacacd0993c5afae4b6db92",
           "20650373": "4fad10d8a477956ac8a31c2ae87565e83fe0ef108d006c677ae0fc2224477317",
           "20650522": "73bf539d101c683118ad519ab19e784b52c4444184219364bfee5b11abd3d88d"}
C51_15 = ("qpcp_continuation_51.pdf", "8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284")
C51_SOURCED15 = {"S121", "S122", "S127"}


def label15(sid):
    return CLASS15_MAINT if sid in MAINT_CHECKED15 else CLASS15
REVIEW15 = "reviewed internally by an AI agent the maintainer operates; not posted; not independent validation"


def record15_problems(sid, rec, step):
    """The discussion decision's binding rules for one record and its steps.json entry."""
    n, note, chk = THREAD15[sid]
    out = [t_ for t_ in (f"{REPO}/{n}", f"{REPO}/{n}#discussioncomment-{note}", f"{REPO}/{n}#discussioncomment-{chk}",
                         SOURCE15[sid], label15(sid), REVIEW15, invited15(sid), "discussion admissions decision",
                         f"{REPO}/{n}#discussioncomment-{note}: `{BODY15[note]}`",
                         f"{REPO}/{n}#discussioncomment-{chk}: `{BODY15[chk]}`",
                         "No novelty or priority is claimed", "outside the contributed admission", "not trusted evidence")
           if t_ not in rec]
    if sid != "S121" and LEAN15 not in rec:
        out.append("outside Lean SHA-256")
    if re.search(r"\b[Rr]eview\s+\d|\bREVIEW\d", rec):
        out.append("names a review by number")
    if "derivedFrom" in step:
        out.append("derivedFrom on a discussion-sourced step")
    if sid not in MAINT_CHECKED15 and CLASS15_MAINT in rec or sid in MAINT_CHECKED15 and CLASS15 in rec:
        out.append("the wrong form of the class label")
    if (INVITED15 if sid in MAINT_CHECKED15 else INVITED15_MAINT) in rec:
        out.append("the wrong form of the invited-accounts sentence")
    if INVITED15_OLD in rec:
        out.append("the invited-accounts sentence from before the correction")
    if sid not in C51_SOURCED15 and any(t_ in rec for t_ in C51_15):
        out.append("names the Continuation 51 file or hash, which is not its own source")
    return out


for i in DISCUSSION:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    prob = record15_problems(i, rec, by_id.get(i, {}))
    check(f"15. {i}'s record binds its thread, note, check, sources and class line, and names no review", not prob, prob)
if "S124" in by_id and (ROOT / "admissions" / "S124.md").is_file():
    r124 = (ROOT / "admissions" / "S124.md").read_text()
    neg15 = [("the check URL removed", r124.replace(f"discussioncomment-{THREAD15['S124'][2]}", "discussioncomment-0"),
              by_id["S124"]),
             ("a review named by number", r124 + "\nSelected by " + " ".join(["review", str(10 ** 7 - 1)]) + ".\n", by_id["S124"]),
             ("the class line removed", r124.replace(CLASS15, "lemma"), by_id["S124"]),
             ("the maintainer's-account label on another account's check", r124.replace(CLASS15, CLASS15_MAINT),
              by_id["S124"]),
             ("a check body hash changed", r124.replace(BODY15[THREAD15["S124"][2]], "0" * 64), by_id["S124"]),
             ("the Continuation 51 hash named by a record whose source it is not", r124 + "\n" + C51_15[1] + "\n",
              by_id["S124"]),
             ("the invited-accounts sentence removed", r124.replace(INVITED15, ""), by_id["S124"]),
             ("S121's own-account sentence on another account's check", r124.replace(INVITED15, INVITED15_MAINT),
              by_id["S124"]),
             ("the sentence from before the correction", r124.replace(INVITED15, INVITED15_OLD), by_id["S124"]),
             ("the sentence from before the correction beside the corrected one",
              r124.replace(INVITED15, INVITED15 + " " + INVITED15_OLD), by_id["S124"]),
             ("derivedFrom on the step", r124, {**by_id["S124"], "derivedFrom": {}})]
    check("15. negative controls: each altered record or step is refused",
          all(record15_problems("S124", r, st) for _, r, st in neg15),
          [name for name, r, st in neg15 if not record15_problems("S124", r, st)])
if "S121" in by_id and (ROOT / "admissions" / "S121.md").is_file():
    r121 = (ROOT / "admissions" / "S121.md").read_text()
    neg121 = [("the shared invited-accounts sentence on the maintainer's own check",
               r121.replace(INVITED15_MAINT, INVITED15)),
              ("the own-account sentence removed", r121.replace(INVITED15_MAINT, ""))]
    check("15. negative controls: S121's record with the wrong or no invited-accounts sentence is refused",
          all(record15_problems("S121", r_, by_id["S121"]) for _, r_ in neg121),
          [n_ for n_, r_ in neg121 if not record15_problems("S121", r_, by_id["S121"])])
DEC15 = ROOT / "docs" / "discussions-admissions-decision.html"
dec15 = DEC15.read_text() if DEC15.is_file() else ""
m15 = re.search(r'<span id="decision-discussions-datetime">(.*?)</span>', dec15)
lst15 = re.search(r"Discussion batch 1: (.*?)\. This list is cumulative\.", re.sub(r"\s+", " ", dec15))
maint15 = re.sub(r"\s+", " ", (ROOT / "MAINTAINERS.md").read_text())
check("15. the decision page exists, its instant is the recorded full dated instant (the placeholder is refused), it lists exactly the "
      "admitted steps cumulatively, and MAINTAINERS.md names the same range",
      bool(m15) and (m15.group(1) == "2026-12-24 17:16 UTC"
                     and re.fullmatch(r"\d{4}-\d{2}-\d{2} \d{2}:\d{2}(:\d{2})? (UTC|[+-]\d{2}:\d{2})", m15.group(1)))
      and bool(lst15) and re.findall(r"S\d{3}", lst15.group(1)) == DISCUSSION
      and CLASS15 in re.sub(r"<[^>]+>", "", re.sub(r"\s+", " ", dec15))
      and "Admitted so far (cumulative): S121 to S128." in maint15,
      (m15 and m15.group(1), lst15 and lst15.group(1)))
# The invited-accounts sentence on the decision page and in MAINTAINERS.md excepts the maintainer's own check (S121).
DEC_INVITED15 = ("The checking accounts for the steps admitted so far, other than the maintainer's own (S121), were "
                 "invited by the maintainer, and each record says so.")
MAINT_INVITED15 = ("the records say the checking accounts so far, other than the maintainer's own, were invited by "
                   "the maintainer.")


def invited_pages15(dec, maint):
    dec, maint = re.sub(r"\s+", " ", dec), re.sub(r"\s+", " ", maint)
    return (DEC_INVITED15 in dec and "The accounts that have checked notes for the steps admitted so far were invited"
            not in dec and MAINT_INVITED15 in maint)


# The correction line under the recorded instant (the instant itself is kept).
CORR15 = ('<p id="decision-discussions-correction">Corrected on <span id="decision-discussions-correction-datetime">'
          '2026-12-25 02:28 UTC</span>: the sentence about invited checking accounts now excepts the maintainer\'s own account. '
          'The rule is unchanged.</p>')


def correction15_ok(dec):
    f_ = re.sub(r"\s+", " ", dec)
    at, cor = f_.find('<span id="decision-discussions-datetime">2026-12-24 17:16 UTC</span>'), f_.find(CORR15)
    # Directly under the instant: the correction is the paragraph right after the one that records it.
    end = f_.find("</p>", at)
    return at >= 0 and end > at and f_[end + len("</p>"):].lstrip().startswith(CORR15)


check("15. the decision page keeps its recorded instant and has the dated correction line directly under it",
      correction15_ok(dec15))
dec15f = re.sub(r"\s+", " ", dec15)
neg_cor15 = [("the correction line removed", dec15f.replace(CORR15, "")),
             ("the correction undated", dec15f.replace("2026-12-25 02:28 UTC", "[date]")),
             ("'The rule is unchanged.' dropped", dec15f.replace(" The rule is unchanged.</p>", "</p>")),
             ("the correction moved into the next section",
              dec15f.replace(CORR15, "").replace('<h2 id="permits">What it permits</h2>',
                                                 '<h2 id="permits">What it permits</h2> ' + CORR15, 1)),
             ("the recorded instant replaced by the correction's", dec15f.replace("2026-12-24 17:16 UTC", "2026-12-25 02:28 UTC", 1))]
check("15. negative controls: each altered correction line, or a replaced instant, is refused",
      all(d_ != dec15f and not correction15_ok(d_) for _, d_ in neg_cor15),
      [n_ for n_, d_ in neg_cor15 if d_ == dec15f or correction15_ok(d_)])
check("15. the decision page and MAINTAINERS.md say the checking accounts other than the maintainer's own were invited",
      invited_pages15(dec15, maint15))
check("15. negative controls: the earlier unqualified sentence on either page is refused",
      not invited_pages15(re.sub(r"\s+", " ", dec15).replace(DEC_INVITED15, "The accounts that have checked notes for the "
                                 "steps admitted so far were invited by the maintainer, and each record says so."), maint15)
      and not invited_pages15(dec15, maint15.replace(", other than the maintainer's own,", "")))
r128 = (ROOT / "admissions" / "S128.md").read_text() if (ROOT / "admissions" / "S128.md").is_file() else ""
REL128 = ("- **Existing steps.** S110 is another scalar bound involving √2; S113 is a ground-energy bound that uses the "
          "same constant 1 − 1/√2.")


def rel128_ok(rec):
    return REL128 in rec and "S110 and S113 are other scalar bounds" not in rec


check("15. S128's record describes S113 as a ground-energy bound with the same constant, not a scalar bound",
      rel128_ok(r128))
neg128 = [("S128's earlier description of S113",
           r128.replace(REL128, "- **Existing steps.** S110 and S113 are other scalar bounds involving √2.")),
          ("the earlier description added beside the new one",
           r128.replace(REL128, REL128 + "\n- S110 and S113 are other scalar bounds involving √2.")),
          ("the Existing steps line removed", r128.replace(REL128 + "\n", ""))]
check("15. negative controls: S128's record with the earlier, both or no description of S113 is refused",
      all(r_ != r128 and not rel128_ok(r_) for _, r_ in neg128),
      [n_ for n_, r_ in neg128 if r_ == r128 or rel128_ok(r_)])
iss15 = {i: ci.body_for(by_id[i]) for i in DISCUSSION if i in by_id}
check("15. each discussion step's issue text carries its record's class label (S121's names the maintainer's "
      "account); no other step's carries either form",
      len(iss15) == len(DISCUSSION) and all(label15(i) in b.lower() and
                                            (CLASS15 if i in MAINT_CHECKED15 else CLASS15_MAINT) not in b.lower()
                                            for i, b in iss15.items())
      and not [i for i in bodies if i not in DISCUSSION and (CLASS15 in bodies[i].lower()
                                                             or CLASS15_MAINT in bodies[i].lower())],
      [i for i, b in iss15.items() if label15(i) not in b.lower()])
c51_named = sorted(p_.stem for p_ in (ROOT / "admissions").glob("S*.md")
                   if any(t_ in p_.read_text() for t_ in C51_15))
check("15. only S121, S122 and S127, whose manuscript source it is, name the Continuation 51 file or hash among the "
      "admission records", c51_named == sorted(C51_SOURCED15), c51_named)
r127 = (ROOT / "admissions" / "S127.md").read_text() if (ROOT / "admissions" / "S127.md").is_file() else ""
check("15. S127's record says the outside Lean file does not prove it as written",
      "It does **not** prove this statement as written" in r127 and "reduced real model" in r127)
check("15. S121's record and S123's record each name the overlap at n = 1",
      "first conjunct of S123" in (ROOT / "admissions" / "S121.md").read_text()
      and "S121 at n = 1" in (ROOT / "admissions" / "S123.md").read_text())
vol15 = (ROOT / "docs" / "volumes.html").read_text()
check("15. the volumes page says some discussion-sourced steps cite its files, and links the decision",
      re.search(r'<li id="discussion-sources">Some discussion-sourced steps cite these files as a manuscript source; '
                r'see the <a href="discussions-admissions-decision.html">', vol15) is not None)
# Two public sentences on the discussion admissions, pinned whole (whitespace normalized), each with negative controls.
STANDING15 = ('<p class="small sans"><b>Nothing in Discussions is a project result.</b> Notes and threads there are '
              'unreviewed and are not counted or credited. The maintainer may admit a checked note\'s statement as a '
              'step under the <a href="discussions-admissions-decision.html">discussion admissions decision</a>; the '
              'note itself stays unreviewed. A post that claims to resolve the conjecture, or any open question, is '
              '“received, not verified” until it has been checked.</p>')
C51_LEDGER15 = ('<li id="continuation-51-ledger"><b>Not in any volumes ledger.</b> This file is not indexed in any '
                'ledger, and no step has it as its <code>derivedFrom</code> source. Three discussion-sourced steps, '
                + ", ".join(sorted(C51_SOURCED15)[:-1]) + " and " + sorted(C51_SOURCED15)[-1]
                + ', cite it as a manuscript source; see the <a href="discussions-admissions-decision.html">discussion '
                'admissions decision</a>.</li>')


def flat15(page):
    return re.sub(r"\s+", " ", page)


def standing15_ok(page):
    m_ = re.search(r'<div class="note" id="research-standing">\s*(.*?)\s*</div>', page, re.S)
    return bool(m_) and flat15(m_.group(1)) == STANDING15


def c51_ledger15_ok(page):
    m_ = re.search(r'<li id="continuation-51-ledger">.*?</li>', page, re.S)
    return bool(m_) and flat15(m_.group(0)) == C51_LEDGER15


res15 = (ROOT / "docs" / "research.html").read_text()
check("15. the research page's standing sentence: not counted or credited; the maintainer may admit a checked note's "
      "statement under the linked decision; the note stays unreviewed", standing15_ok(res15))
res15f = flat15(res15)
neg_res15 = [("the earlier 'counted, credited or admitted' wording",
              res15f.replace("not counted or credited.", "not counted, credited or admitted.")),
             ("the decision link removed", res15f.replace('<a href="discussions-admissions-decision.html">discussion '
                                                         'admissions decision</a>', "discussion admissions decision")),
             ("'the note itself stays unreviewed' dropped", res15f.replace("; the note itself stays unreviewed", "")),
             ("the note's standing raised", res15f.replace("the note itself stays unreviewed", "the note becomes reviewed"))]
check("15. negative controls: each altered research standing sentence is refused",
      all(r_ != res15f and not standing15_ok(r_) for _, r_ in neg_res15),
      [n_ for n_, r_ in neg_res15 if r_ == res15f or standing15_ok(r_)])
check("15. the volumes page's Continuation 51 ledger item: no derivedFrom step; exactly S121, S122 and S127 cite it, "
      "with the decision linked", c51_ledger15_ok(vol15))
vol15f = flat15(vol15)
neg_vol15 = [("the earlier 'no step is derived from it' wording",
              vol15f.replace("no step has it as its <code>derivedFrom</code> source. Three discussion-sourced steps, "
                             "S121, S122 and S127, cite it as a manuscript source; see the <a "
                             'href="discussions-admissions-decision.html">discussion admissions decision</a>.',
                             "no step is derived from it.")),
             ("a step that does not cite it named", vol15f.replace("S121, S122 and S127, cite it", "S121, S122 and S124, cite it")),
             ("a citing step left out", vol15f.replace("Three discussion-sourced steps, S121, S122 and S127,",
                                                       "Two discussion-sourced steps, S121 and S122,")),
             ("the decision link removed", vol15f.replace('cite it as a manuscript source; see the <a href="discussions-'
                                                          'admissions-decision.html">discussion admissions decision</a>',
                                                          "cite it as a manuscript source"))]
check("15. negative controls: each altered Continuation 51 ledger item is refused",
      all(v_ != vol15f and not c51_ledger15_ok(v_) for _, v_ in neg_vol15),
      [n_ for n_, v_ in neg_vol15 if v_ == vol15f or c51_ledger15_ok(v_)])
check("15. the admitted kinds: 11 exercise, 12 library application, 21 program target; classes 29 lemma, "
      "15 program-step; 18 exercise-flagged; 104 steps",
      kinds == {"exercise": 11, "library-application": 12, "program-target": 21}
      and classes == {"lemma": 29, "program-step": 15}
      and sum(1 for s in steps if s.get("exercise") is True) == 18 and len(steps) == 104,
      (kinds, classes, sum(1 for s in steps if s.get("exercise") is True), len(steps)))

print()
print(f"{len(failures)} failed" if failures else "all passed")
sys.exit(1 if failures else 0)
