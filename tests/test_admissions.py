#!/usr/bin/env python3
"""Maintainer-admitted founding steps (MAINTAINERS.md, "Admitting founding steps").

  1. Every step from S061 on has an admission; S001-S060 have none. Each
     admission names a known kind and class and its record at exactly
     admissions/<id>.md, a regular file.
  2. Each record carries the standing line, its stable id, the statement
     exactly as QPCP/Statements.lean has it, the class and count kind of
     steps.json, the Mathlib pin of lake-manifest.json, and every required
     section (the shorter form of the discussion admissions decision for the
     steps admitted under it, section 15, and for the steps admitted under the
     volumes admissions decision, section 18); it contains no proof.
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
     placeholder is refused). (The admitted kinds were then 11 exercise, 12
     library application, 21 program target; classes 29 lemma, 15
     program-step; 18 exercise-flagged steps; and the steps 104; section 16
     has the current totals.) Since discussion batch 2 the decision page lists
     both batches cumulatively, MAINTAINERS.md names S121 to S133, the
     maintainer's own checks are S121, S132 and S133, and S133 also cites
     Continuation 51.
 16. Discussion batch 2 (the same decision): exactly S129 to S133 are added,
     the next ids after S128, each of class lemma with no deps, background,
     label, exercise flag or derivedFrom, each retaining its valid admission
     record in the shorter form, with the program, difficulty and kind
     recommended in its record. Each record binds its thread, the note (for
     S132 and S133 a note in the thread the question was split from, #366 and
     #389), the check by a different account, each body's SHA-256, its
     manuscript source's SHA-256 (none for S132), the outside Lean file's
     SHA-256 for S129 to S131, the class line (the maintainer's-account form for
     S132 and S133) and the matching invited-accounts sentence; names no
     review; and has a Relationship section. Each Lean body keeps the
     hypotheses and conclusions that carry its scope; each issue text carries
     its record's class label. Negative controls: a record without its note or
     check URL, with a changed body hash, with the other class-line or
     invited-accounts form, with a review number, without the outside Lean
     hash, with another source's hash, or with derivedFrom on its step. The
     decision page's dated update line (directly after the correction line)
     and its batch 2 sentence in the tests-and-pins list are pinned whole,
     with negative controls. (The
     admitted kinds were then 11 exercise, 14 library application, 24 program
     target; classes 34 lemma, 15 program-step; 18 exercise-flagged steps; and
     the steps 109; section 18 has the current totals.)
 17. The check row of each discussion-sourced record (S121 to S133) binds its
     check comment and names that comment's author as the GitHub API gave it
     (pinned here; a check by the maintainer's account is pinned by a marker,
     its login read from maintainers.json and never written here), and the
     decision page's two lists of steps checked by the maintainer's account
     are exactly those. Negative controls: another author, the maintainer's
     account for another's check or the reverse, another comment, another
     list.
 18. Volumes admissions batch 1 (the volumes admissions decision,
     docs/volumes-admissions-decision.html): exactly S134 to S167 are added,
     the next ids after S133, with no deps, background, label or derivedFrom,
     each retaining its valid admission record in the shorter form, with the
     program, difficulty, kind, class and exercise flag recommended in its
     record, in a "Volumes admissions batch 1" section. Each record names the
     decision, its own source file, that file's SHA-256 as
     docs/volumes/index.json gives it and its PDF page, carries the class line
     and the internal-review sentence, says the step has no derivedFrom, and
     names no review, no other volume file or hash and no recovered LaTeX.
     Each issue text carries the class line. The decision page's instant and
     cumulative list, MAINTAINERS.md's range and the three volumes-page
     sentences (Continuation 51 and Continuation 50 ledger items, the archive
     list's item) are pinned whole, with negative controls (since section 19,
     in their cumulative form). (The admitted kinds were then 14 exercise, 35
     library application, 34 program target; classes 65 lemma, 18
     program-step; 21 exercise-flagged steps; and the steps 143; section 19
     has the current totals.)
 19. Volumes admissions batch 2 (the same decision): exactly S168 to S200 are
     added, the next ids after S167, under the same rules as section 18, in
     a "Volumes admissions batch 2" section, with the recommended program,
     difficulty, kind, class and exercise flag. Every volumes-admissions
     record (both batches) names its source file with the volume label
     pinned here, and its provenance paragraph names no second, different
     SHA-256 or source page ("PDF page N (printed page"). The decision
     page's dated batch 2 update line and its three sentences "This decision
     admits nothing by itself.", "It opens no route for contributors." and
     "It is not a decision about the correctness of any volume." are pinned
     whole, with negative controls. (The admitted kinds were then 17
     exercise, 45 library application, 54 program target; classes 91 lemma,
     25 program-step; 24 exercise-flagged steps; and the steps 176; section
     20 has the current totals.)
 20. Volumes admissions batch 3 (the same decision): exactly S201 to S224 are
     added, the next ids after S200, under the same rules as section 18, in
     a "Volumes admissions batch 3" section, with the recommended program,
     difficulty, kind, class and exercise flag. Every volumes-admissions
     record (all three batches) has exactly one Source row, whose section
     label (the text after the volume label) is pinned here, and which names
     one SHA-256 and one source page, its own, as the provenance paragraph
     does. The decision page's dated batch 3 update line is pinned whole,
     with negative controls. The admitted kinds are then 22 exercise, 54
     library application, 64 program target; classes 114 lemma, 26
     program-step; 29 exercise-flagged steps; and the steps 200.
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
# Discussion batch 2, under the same decision and record form.
DISCUSSION2 = ["S129", "S130", "S131", "S132", "S133"]
# The volumes admissions decision (docs/volumes-admissions-decision.html): the same shorter form, for exactly the
# steps admitted under it (section 18).
VOLUMES1 = [f"S{n}" for n in range(134, 168)]
# Those of them whose own source is Continuation 51 (section 18 pins every source).
C51_VOLUMES1 = [f"S{n}" for n in (*range(134, 143), *range(150, 155))]
# Volumes admissions batch 2, under the same decision and record form (section 19), and those of its steps whose own
# source is Continuation 51.
VOLUMES2 = [f"S{n}" for n in range(168, 201)]
C51_VOLUMES2 = [f"S{n}" for n in range(169, 173)]
# Volumes admissions batch 3, under the same decision and record form (section 20); none cites Continuation 51.
VOLUMES3 = [f"S{n}" for n in range(201, 225)]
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
    problems += [h for h in (DISCUSSION_SECTIONS if sid in DISCUSSION + DISCUSSION2 + VOLUMES1 + VOLUMES2 + VOLUMES3 else SECTIONS) if h not in rec]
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
MAINT_CHECKED15 = {"S121", "S132", "S133"}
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
C51_SOURCED15 = {"S121", "S122", "S127", "S133"}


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
lst15 = re.search(r"Discussion batch 1: (.*?)\. Discussion batch 2: (.*?)\. This list is cumulative\.",
                  re.sub(r"\s+", " ", dec15))
maint15 = re.sub(r"\s+", " ", (ROOT / "MAINTAINERS.md").read_text())
check("15. the decision page exists, its instant is the recorded full dated instant (the placeholder is refused), it lists exactly the "
      "admitted steps cumulatively, and MAINTAINERS.md names the same range",
      bool(m15) and (m15.group(1) == "2026-12-24 17:16 UTC"
                     and re.fullmatch(r"\d{4}-\d{2}-\d{2} \d{2}:\d{2}(:\d{2})? (UTC|[+-]\d{2}:\d{2})", m15.group(1)))
      and bool(lst15) and re.findall(r"S\d{3}", lst15.group(1)) == DISCUSSION
      and re.findall(r"S\d{3}", lst15.group(2)) == DISCUSSION2
      and CLASS15 in re.sub(r"<[^>]+>", "", re.sub(r"\s+", " ", dec15))
      and "Admitted so far (cumulative): S121 to S133." in maint15,
      (m15 and m15.group(1), lst15 and lst15.groups()))
# The invited-accounts sentence on the decision page and in MAINTAINERS.md excepts the maintainer's own checks (S121;
# since discussion batch 2 also S132 and S133).
DEC_INVITED15 = ("The checking accounts for the steps admitted so far, other than the maintainer's own (S121, S132 and "
                 "S133), were "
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
      and not [i for i in bodies if i not in DISCUSSION + DISCUSSION2 and (CLASS15 in bodies[i].lower()
                                                             or CLASS15_MAINT in bodies[i].lower())],
      [i for i, b in iss15.items() if label15(i) not in b.lower()])
c51_named = sorted(p_.stem for p_ in (ROOT / "admissions").glob("S*.md")
                   if any(t_ in p_.read_text() for t_ in C51_15))
check("15. only S121, S122, S127 and S133, whose manuscript source it is, and the volumes-admissions records whose "
      "own source it is (section 18), name the Continuation 51 file or hash among the admission records",
      c51_named == sorted(list(C51_SOURCED15) + C51_VOLUMES1 + C51_VOLUMES2), c51_named)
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
# The volumes-admissions sentence of the Continuation 51 ledger item, as volumes admissions batch 2 (section 19) left it.
C51_VOLUMES_SENTENCE = ('Eighteen steps admitted under the volumes admissions decision, S134 to S142, S150 to S154 and '
                        'S169 to S172, cite it as their source; see the <a href="volumes-admissions-decision.html">volumes '
                        'admissions decision</a>.')
C51_LEDGER15 = ('<li id="continuation-51-ledger"><b>Not in any volumes ledger.</b> This file is not indexed in any '
                'ledger, and no step has it as its <code>derivedFrom</code> source. Four discussion-sourced steps, '
                + ", ".join(sorted(C51_SOURCED15)[:-1]) + " and " + sorted(C51_SOURCED15)[-1]
                + ', cite it as a manuscript source; see the <a href="discussions-admissions-decision.html">discussion '
                'admissions decision</a>. ' + C51_VOLUMES_SENTENCE + '</li>')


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
check("15. the volumes page's Continuation 51 ledger item: no derivedFrom step; exactly S121, S122, S127 and S133 cite it "
      "as a manuscript source, with the decision linked (and, since section 18, the volumes-admissions steps)", c51_ledger15_ok(vol15))
vol15f = flat15(vol15)
neg_vol15 = [("the earlier 'no step is derived from it' wording",
              vol15f.replace("no step has it as its <code>derivedFrom</code> source. Four discussion-sourced steps, "
                             "S121, S122, S127 and S133, cite it as a manuscript source; see the <a "
                             'href="discussions-admissions-decision.html">discussion admissions decision</a>.',
                             "no step is derived from it.")),
             ("a step that does not cite it named", vol15f.replace("S121, S122, S127 and S133, cite it",
                                                                   "S121, S122, S124 and S133, cite it")),
             ("a citing step left out", vol15f.replace("Four discussion-sourced steps, S121, S122, S127 and S133,",
                                                       "Three discussion-sourced steps, S121, S122 and S127,")),
             ("the decision link removed", vol15f.replace('cite it as a manuscript source; see the <a href="discussions-'
                                                          'admissions-decision.html">discussion admissions decision</a>',
                                                          "cite it as a manuscript source"))]
check("15. negative controls: each altered Continuation 51 ledger item is refused",
      all(v_ != vol15f and not c51_ledger15_ok(v_) for _, v_ in neg_vol15),
      [n_ for n_, v_ in neg_vol15 if v_ == vol15f or c51_ledger15_ok(v_)])
# 16.
check("16. discussion batch 2: S129 to S133 exist, and they are the next ids after S128",
      all(i in by_id for i in DISCUSSION2) and "S128" in ids
      and ids[ids.index("S128") + 1:ids.index("S128") + 6] == DISCUSSION2, [i for i in DISCUSSION2 if i not in by_id])
got16 = {i: (by_id[i]["deps"], by_id[i].get("background", []), by_id[i].get("exercise"), by_id[i].get("label"),
             by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"],
             by_id[i]["difficulty"], "derivedFrom" in by_id[i]) for i in DISCUSSION2 if i in by_id}
want16 = {"S129": ([], [], None, None, "program-target", "lemma", "locality", 3, False),
          "S130": ([], [], None, None, "library-application", "lemma", "foundations", 2, False),
          "S131": ([], [], None, None, "library-application", "lemma", "locality", 2, False),
          "S132": ([], [], None, None, "program-target", "lemma", "gap", 3, False),
          "S133": ([], [], None, None, "program-target", "lemma", "gap", 3, False)}
check("16. discussion batch 2: class lemma, the recommended kinds, programs and difficulties; no exercise flag, deps, "
      "background, label or derivedFrom", got16 == want16, got16)
check("16. discussion batch 2: each step retains its valid admission record",
      all(i in by_id and bs.admission_of(by_id[i], ROOT) is not None for i in DISCUSSION2))
body16 = {i: (re.search(rf"^def {i} : Prop :=\n(.*?)(?=\n\n|\nend )", src, re.S | re.M) or re.search("", "")).group(0)
          for i in DISCUSSION2}
KEEP16 = {"S129": ("(-1 : ℂ) ^ (qL x + qR z + x ⬝ᵥ (C *ᵥ z)).val", "Real.sqrt (2 ^ (m + n))", "M * Mᴴ",
                   "ρ * ρ = ((2 : ℂ) ^ C.rank)⁻¹ • ρ ∧ ρ.rank = 2 ^ C.rank"),
          "S130": ("0 ≤ γ → γ ≤ Γ → Γ < 1", "(1 - Γ ^ 2) / (1 - γ ^ 2)", "∑ i, (K i)ᴴ * K i = 1",
                   "∑ i, (K i)ᴴ * r₀ * K i = f • r₀", "∑ i, (K i)ᴴ * r₁ Γ * K i = f • r₁ γ"),
          "S131": ("0 < g → g < 1 → Vᵀ * V = 1", "Real.sqrt (1 - g ^ 2)", "∏ i, letter (w i) (x i) (y i)",
                   "A ∈ Submodule.span ℝ (Set.range fun w => Vᵀ * T w * V)"),
          "S132": ("IsStarProjection (P i)", "P i * P j ≠ P j * P i).card ≤ d", "(∀ i j, 0 ≤ c i j)",
                   "∑ i, ∑ j, x i * c i j * x j ≤ Γ * ∑ i, x i ^ 2", "Γ < 1", "S.card < t",
                   "(1 - Γ) * (⌈(t : ℝ) / ((d : ℝ) + 1)⌉₊ : ℝ) * (star v ⬝ᵥ v).re ≤ energyOn (∑ i, P i) v"),
          "S133": ("Jᴴ * J = 1", "|b z - c| ≤ 1 / 4", "0 < g₀", "(1 / 2 + g₀ / 2) * (star v ⬝ᵥ v).re ≤ mean v",
                   "IsStateOn ψ", "S zs ≤ R * (1 / 2 + g₀ / 6)", "mean w ≤ 1 / 2 - g₀ / 2",
                   "R * (1 / 2 - g₀ / 6) ≤ S zs", "Real.exp (-(8 * R * g₀ ^ 2 / 9))")}
check("16. each body keeps the hypotheses and conclusions that carry its scope, and adds no definition",
      all(t_ in body16[i] for i in DISCUSSION2 for t_ in KEEP16[i])
      and not re.search(r"^(noncomputable )?(def|abbrev|structure|class|instance) (?!S\d{3} : Prop)", src, re.M),
      {i: [t_ for t_ in KEEP16[i] if t_ not in body16[i]] for i in DISCUSSION2})
# Thread; the note's thread and id; the check's id (in the thread itself).
THREAD16 = {"S129": (374, 374, "20650378", "20650499"), "S130": (376, 376, "20650273", "20650538"),
            "S131": (377, 377, "20650365", "20650501"), "S132": (395, 366, "20657496", "20691365"),
            "S133": (400, 389, "20652850", "20691369")}
SOURCE16 = {"S129": "f279a461beabdc5331c80931eccb903a53d2bb6dadf49fc7327b1a71536cdbff",
            "S130": "9b2b10240d10bb94b37739e949bee0b6db2ba74dce4e4304597e8f712541c813",
            "S131": "98aec3c5ebd786f5ae18677537877745f34073f8ebd58d4aaa7e48764e625f70",
            "S132": None,
            "S133": "8675258f386d58ba66b3b39a2230c3ebf38301cd8ae13310fc19317833a73284"}
LEAN16 = {"S129", "S130", "S131"}
BODY16 = {"20650378": "642cb3feeac0bb6cfb8549c8961ace4c34e83a17667c891bdd7a5fcb23821ef6",
          "20650499": "12c5b519e9e86832b633b97e6a53779739e43bb05f813e4be31abed64191aea7",
          "20650273": "714dc0c71887a8f4f7799b1d6987dc76432bd2aca3cf2bd873b68c90426d8456",
          "20650538": "de45c116f55ab76dd0001088911147132a0c27421ae4646f2f2440289d96ac45",
          "20650365": "e080839a4ab9daadbb141ae547d6d8b17633ff7017ea424fc38702d8b05575ca",
          "20650501": "cca5d452559e1f31c0b5576499aec1eab42e459ef647cfe8a6cfaa95583c49fe",
          "20657496": "e6345ab176329527ede34de76c94719998be9bf6340097915ba241c9b7508d67",
          "20691365": "e48323e8c4fedf0940eecf032c964860806cb5d80f9c91988b7fc30a3b30986f",
          "20652850": "5a782dd22298c660fa0bfdf382fa160bbb0aeb6a2b053ab9e1a8ed7dbe9c1870",
          "20691369": "7db7eba8dd1d3c0c5eab1f2979d45f2b9da196887a9d0aa28c84303e88167c76"}
ALL_SOURCES16 = {h for h in list(SOURCE16.values()) + list(SOURCE15.values()) if h}


def record16_problems(sid, rec, step):
    """The discussion decision's binding rules for one batch 2 record and its steps.json entry."""
    n, nn, note, chk = THREAD16[sid]
    want = [f"{REPO}/{n}", f"{REPO}/{nn}#discussioncomment-{note}", f"{REPO}/{n}#discussioncomment-{chk}",
            label15(sid), REVIEW15, invited15(sid), "discussion admissions decision",
            f"{REPO}/{nn}#discussioncomment-{note}: `{BODY16[note]}`",
            f"{REPO}/{n}#discussioncomment-{chk}: `{BODY16[chk]}`",
            "No novelty or priority is claimed", "outside the contributed admission", "not trusted evidence",
            "## Relationship"]
    if SOURCE16[sid]:
        want.append(SOURCE16[sid])
    if sid in LEAN16:
        want.append(LEAN15)
    out = [t_ for t_ in want if t_ not in rec]
    if sid not in LEAN16 and LEAN15 in rec:
        out.append("an outside Lean hash on a step that relies on none")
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
    if set(re.findall(r"\b[0-9a-f]{64}\b", rec)) & (ALL_SOURCES16 - {SOURCE16[sid]}):
        out.append("names another step's manuscript hash")
    return out


for i in DISCUSSION2:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    prob = record16_problems(i, rec, by_id.get(i, {}))
    check(f"16. {i}'s record binds its thread, note, check, sources and class line, and names no review", not prob, prob)
for sid_ in ("S130", "S132"):
    if sid_ not in by_id or not (ROOT / "admissions" / f"{sid_}.md").is_file():
        continue
    r_ = (ROOT / "admissions" / f"{sid_}.md").read_text()
    n_, nn_, note_, chk_ = THREAD16[sid_]
    other_label = CLASS15 if sid_ in MAINT_CHECKED15 else CLASS15_MAINT
    other_inv = INVITED15 if sid_ in MAINT_CHECKED15 else INVITED15_MAINT
    neg16 = [("the note URL removed", r_.replace(f"discussioncomment-{note_}", "discussioncomment-0"), by_id[sid_]),
             ("the check URL removed", r_.replace(f"discussioncomment-{chk_}", "discussioncomment-0"), by_id[sid_]),
             ("a note body hash changed", r_.replace(BODY16[note_], "0" * 64), by_id[sid_]),
             ("a review named by number", r_ + "\nSelected by " + " ".join(["review", str(10 ** 7 - 1)]) + ".\n",
              by_id[sid_]),
             ("the other form of the class line", r_.replace(label15(sid_), other_label), by_id[sid_]),
             ("the other form of the invited-accounts sentence", r_.replace(invited15(sid_), other_inv), by_id[sid_]),
             ("another step's manuscript hash", r_ + "\n" + SOURCE16["S129"] + "\n", by_id[sid_]),
             ("derivedFrom on the step", r_, {**by_id[sid_], "derivedFrom": {}})]
    if sid_ in LEAN16:
        neg16.append(("the outside Lean hash removed", r_.replace(LEAN15, "0" * 64), by_id[sid_]))
    else:
        neg16.append(("an outside Lean hash added", r_ + "\n" + LEAN15 + "\n", by_id[sid_]))
    check(f"16. negative controls: each altered {sid_} record or step is refused",
          all(record16_problems(sid_, r, st) for _, r, st in neg16),
          [name for name, r, st in neg16 if not record16_problems(sid_, r, st)])
iss16 = {i: ci.body_for(by_id[i]) for i in DISCUSSION2 if i in by_id}
check("16. each batch 2 step's issue text carries its record's class label (S132's and S133's name the maintainer's "
      "account)",
      len(iss16) == len(DISCUSSION2) and all(label15(i) in b.lower() and
                                             (CLASS15 if i in MAINT_CHECKED15 else CLASS15_MAINT) not in b.lower()
                                             for i, b in iss16.items()),
      [i for i, b in iss16.items() if label15(i) not in b.lower()])
# The decision page's dated update line for this batch, directly after the correction line, and its sentence in
# the tests-and-pins list; each pinned whole (whitespace normalized), with negative controls.
UPDATE16 = ('<p id="decision-discussions-update-2">Updated on <span id="decision-discussions-update-2-datetime">'
            '2026-12-25 07:06 UTC</span>: discussion batch 2 added to the cumulative list.</p>')
TESTS16 = ('<li id="tests-batch-2">Discussion batch 2 (S129 to S133): <code>tests/test_admissions.py</code> section 16 '
           'pins its steps, records, issue labels and totals, and section 15\'s shared checks cover both batches; '
           '<code>tests/test_volumes_batch.py</code> check 9 also allows S129 to S131 to name their own manuscript '
           'source and re-pins <code>steps.json</code> and <code>QPCP/Statements.lean</code>; '
           '<code>tests/test_volumes_ledger.py</code> check 7 counts 109 steps; and the pilot sheet is re-recorded at '
           'the statements commit.</li>')


def update16_ok(dec):
    f_ = re.sub(r"\s+", " ", dec)
    return f_.find(CORR15 + " " + UPDATE16 + " </blockquote>") >= 0 and f_.count("decision-discussions-update-2\"") == 1


def tests16_ok(dec):
    f_ = re.sub(r"\s+", " ", dec)
    m_ = re.search(r'<h2 id="tests">.*?</ul>', f_)
    return bool(m_) and m_.group(0).endswith(TESTS16 + " </ul>")


check("16. the decision page has the dated update line for discussion batch 2 directly after the correction line",
      update16_ok(dec15))
neg_upd16 = [("the update line removed", dec15f.replace(UPDATE16, "")),
             ("the update undated", dec15f.replace("2026-12-25 07:06 UTC", "[date]")),
             ("the update dated otherwise", dec15f.replace("2026-12-25 07:06 UTC", "2026-12-25 07:07 UTC")),
             ("the update moved into the next section",
              dec15f.replace(UPDATE16, "").replace('<h2 id="permits">What it permits</h2>',
                                                   '<h2 id="permits">What it permits</h2> ' + UPDATE16, 1))]
check("16. negative controls: each altered or moved update line is refused",
      all(d_ != dec15f and not update16_ok(d_) for _, d_ in neg_upd16),
      [n_ for n_, d_ in neg_upd16 if d_ == dec15f or update16_ok(d_)])
check("16. the decision page's tests-and-pins list ends with the batch 2 sentence", tests16_ok(dec15))
neg_tst16 = [("the batch 2 sentence removed", dec15f.replace(TESTS16, "")),
             ("the step count changed", dec15f.replace("check 7 counts 109 steps", "check 7 counts 104 steps"))]
check("16. negative controls: a missing or altered batch 2 sentence is refused",
      all(d_ != dec15f and not tests16_ok(d_) for _, d_ in neg_tst16),
      [n_ for n_, d_ in neg_tst16 if d_ == dec15f or tests16_ok(d_)])

# 17.
# The author of each discussion-sourced step's bound check comment, as the GitHub GraphQL API returned it on
# 2026-12-25 (UTC). A check by the maintainer's account is pinned as MAINT_LOGIN17, a marker, not a login: the
# maintainer's login is read from maintainers.json and never written into this file.
MAINT_LOGIN17 = "(the maintainer's account)"
MAINT_LOGINS17 = {m["login_at_review"].lower() for m in json.loads((ROOT / "maintainers.json").read_text())
                  if m.get("login_at_review")}
CHECK_AUTHOR17 = {"S121": MAINT_LOGIN17, "S122": "OmmyZhang", "S123": "vincent97198", "S124": "vincent97198",
                  "S125": "vincent97198", "S126": "vincent97198", "S127": "vincent97198", "S128": "vincent97198",
                  "S129": "vincent97198", "S130": "vincent97198", "S131": "vincent97198", "S132": MAINT_LOGIN17,
                  "S133": MAINT_LOGIN17}
MAINT_ROW17 = "by the maintainer's account (agents the maintainer runs)"


def check_row17(rec):
    m_ = re.search(r"^\| Check by a different account \|(.*)$", rec, re.M)
    return m_.group(1) if m_ else ""


def check_row17_problems(sid, rec):
    """The record's check row binds the bound check comment and names its author as the API gave it."""
    n_, chk_ = (THREAD15[sid][0], THREAD15[sid][2]) if sid in THREAD15 else (THREAD16[sid][0], THREAD16[sid][3])
    row = check_row17(rec)
    out = []
    if f"{REPO}/{n_}#discussioncomment-{chk_}" not in row:
        out.append("the check row does not bind the check comment")
    author = CHECK_AUTHOR17[sid]
    if author == MAINT_LOGIN17:
        if MAINT_ROW17 not in row:
            out.append("the check row does not name the maintainer's account")
    elif (not re.search(rf", by {re.escape(author)}\s*\|?\s*$", row) or MAINT_ROW17 in row
          or author.lower() in MAINT_LOGINS17):
        out.append(f"the check row does not name {author}")
    if any(x in row.lower() for x in MAINT_LOGINS17):
        out.append("the check row names the maintainer's login")
    return out


check("17. the check authors are pinned for exactly the discussion-sourced steps, and maintainers.json names the "
      "maintainer's login, which no pinned author is",
      sorted(CHECK_AUTHOR17) == sorted(DISCUSSION + DISCUSSION2) and bool(MAINT_LOGINS17)
      and not {a.lower() for a in CHECK_AUTHOR17.values()} & MAINT_LOGINS17)
for i in DISCUSSION + DISCUSSION2:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    prob = check_row17_problems(i, rec)
    check(f"17. {i}'s check row names the author of its bound check comment", not prob, prob)
r17 = (ROOT / "admissions" / "S123.md").read_text() if (ROOT / "admissions" / "S123.md").is_file() else ""
r17m = (ROOT / "admissions" / "S132.md").read_text() if (ROOT / "admissions" / "S132.md").is_file() else ""
neg17 = [("S123's author renamed", "S123", r17.replace(", by vincent97198", ", by OmmyZhang", 1)),
         ("S123 attributed to the maintainer's account", "S123",
          r17.replace(", by vincent97198", ", " + MAINT_ROW17, 1)),
         ("S132 attributed to another account", "S132", r17m.replace(MAINT_ROW17, "by vincent97198", 1)),
         ("S123's check comment id changed", "S123", r17.replace("discussioncomment-20650500", "discussioncomment-1"))]
check("17. negative controls: a check row with another author or comment is refused",
      all(r_ and check_row17_problems(sid_, r_) for _, sid_, r_ in neg17),
      [n_ for n_, sid_, r_ in neg17 if not (r_ and check_row17_problems(sid_, r_))])
# The steps checked by the maintainer's account: the set the label and sentence tests use, the pinned authors, and
# both lists on the decision page (the class-line paragraph and the invited-accounts sentence) agree.
maint17 = sorted(i for i, a in CHECK_AUTHOR17.items() if a == MAINT_LOGIN17)


def maint_lists17(dec):
    f_ = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", dec))
    a_ = re.search(r"checked by the maintainer's account; statement reviewed internally; no specialist review \(([^)]*)\)",
                   f_)
    b_ = re.search(r"other than the maintainer's own \(([^)]*)\), were invited", f_)
    return [re.findall(r"S\d{3}", m_.group(1)) if m_ else None for m_ in (a_, b_)]


check("17. the decision page's lists of steps checked by the maintainer's account are exactly those whose bound check "
      "comment the maintainer's account wrote",
      sorted(MAINT_CHECKED15) == maint17 and maint_lists17(dec15) == [maint17, maint17], maint_lists17(dec15))
neg17d = [("S133 dropped from the class-line list", dec15.replace("(S121, S132 and S133). The feed", "(S121 and S132). The feed")),
          ("S123 added to the invited-accounts list",
           re.sub(r"other than the maintainer's own \(S121, S132 and\s+S133\)",
                  "other than the maintainer's own (S121, S123, S132 and S133)", dec15))]
check("17. negative controls: a decision page with another list is refused",
      all(d_ != dec15 and maint_lists17(d_) != [maint17, maint17] for _, d_ in neg17d),
      [n_ for n_, d_ in neg17d if d_ == dec15 or maint_lists17(d_) == [maint17, maint17]])

# 18.
check("18. volumes admissions batch 1: S134 to S167 exist, and they are the next ids after S133",
      all(i in by_id for i in VOLUMES1) and "S133" in ids
      and ids[ids.index("S133") + 1:ids.index("S133") + 35] == VOLUMES1, [i for i in VOLUMES1 if i not in by_id])
SECTION18 = "Volumes admissions batch 1: from the published research volumes"
got18 = {i: (by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"], by_id[i]["difficulty"],
             by_id[i].get("exercise")) for i in VOLUMES1 if i in by_id}
want18 = {"S134": ("library-application", "lemma", "foundations", 3, None),
          "S135": ("library-application", "lemma", "foundations", 2, None),
          "S136": ("library-application", "lemma", "classical", 2, None),
          "S137": ("exercise", "lemma", "foundations", 1, True),
          "S138": ("library-application", "lemma", "foundations", 2, None),
          "S139": ("library-application", "lemma", "classical", 2, None),
          "S140": ("library-application", "lemma", "classical", 2, None),
          "S141": ("exercise", "lemma", "classical", 1, True),
          "S142": ("exercise", "lemma", "gap", 1, True),
          "S143": ("program-target", "program-step", "gap", 3, None),
          "S144": ("library-application", "lemma", "gap", 2, None),
          "S145": ("library-application", "lemma", "gap", 2, None),
          "S146": ("library-application", "lemma", "gap", 2, None),
          "S147": ("library-application", "lemma", "locality", 2, None),
          "S148": ("library-application", "lemma", "gap", 3, None),
          "S149": ("library-application", "lemma", "foundations", 2, None),
          "S150": ("program-target", "program-step", "gap", 3, None),
          "S151": ("library-application", "lemma", "gap", 3, None),
          "S152": ("library-application", "lemma", "locality", 3, None),
          "S153": ("program-target", "program-step", "classical", 3, None),
          "S154": ("library-application", "lemma", "gap", 2, None),
          "S155": ("library-application", "lemma", "gap", 3, None),
          "S156": ("library-application", "lemma", "gap", 3, None),
          "S157": ("library-application", "lemma", "locality", 2, None),
          "S158": ("program-target", "lemma", "gap", 3, None),
          "S159": ("program-target", "lemma", "gap", 2, None),
          "S160": ("program-target", "lemma", "gap", 2, None),
          "S161": ("program-target", "lemma", "gap", 3, None),
          "S162": ("program-target", "lemma", "gap", 2, None),
          "S163": ("library-application", "lemma", "classical", 2, None),
          "S164": ("program-target", "lemma", "gap", 3, None),
          "S165": ("library-application", "lemma", "foundations", 2, None),
          "S166": ("program-target", "lemma", "gap", 3, None),
          "S167": ("library-application", "lemma", "foundations", 2, None)}
check("18. volumes admissions batch 1: the recommended kinds, classes, programs, difficulties and exercise flags",
      got18 == want18, {i: got18.get(i) for i in VOLUMES1 if got18.get(i) != want18[i]})
check("18. volumes admissions batch 1: its own section; no deps, background, label or derivedFrom; a valid record",
      all(i in by_id and by_id[i]["section"] == SECTION18 and by_id[i]["deps"] == [] and not by_id[i].get("background")
          and "label" not in by_id[i] and "derivedFrom" not in by_id[i]
          and bs.admission_of(by_id[i], ROOT) is not None for i in VOLUMES1),
      [i for i in VOLUMES1 if i in by_id and (by_id[i]["section"] != SECTION18 or "derivedFrom" in by_id[i])])
# Each step's own source: file and PDF page; the hash is read from docs/volumes/index.json.
C47_18, C50_18, C51_18 = "qpcp_continuation_47.pdf", "qpcp_continuation_50-consolidated.pdf", "qpcp_continuation_51.pdf"
SOURCE18 = {"S134": (C51_18, 8), "S135": (C51_18, 110), "S136": (C51_18, 116), "S137": (C51_18, 117),
            "S138": (C51_18, 6), "S139": (C51_18, 113), "S140": (C51_18, 119), "S141": (C51_18, 110),
            "S142": (C51_18, 7), "S143": (C47_18, 55), "S144": (C47_18, 52), "S145": (C47_18, 52),
            "S146": (C47_18, 52), "S147": (C47_18, 51), "S148": (C50_18, 175), "S149": (C50_18, 186),
            "S150": (C51_18, 108), "S151": (C51_18, 65), "S152": (C51_18, 86), "S153": (C51_18, 57),
            "S154": (C51_18, 133), "S155": (C50_18, 390), "S156": (C50_18, 403), "S157": (C50_18, 236),
            "S158": (C50_18, 29), "S159": (C50_18, 22), "S160": (C50_18, 37), "S161": (C50_18, 34),
            "S162": (C50_18, 110), "S163": (C50_18, 73), "S164": (C50_18, 31), "S165": (C50_18, 192),
            "S166": (C50_18, 5), "S167": (C50_18, 33)}
# Section 19's sources (volumes admissions batch 2): file and PDF page; the hash is read from docs/volumes/index.json.
V17_19, IX_19, XIII_19 = "quantum_pcp_research_volumes_I_VII_openai_agents.pdf", \
    "quantum_pcp_continuation_IX_codex_agents.pdf", "quantum_pcp_continuation_XIII.pdf"
C17_19, C18_19, C20_19, C34_19, C35_19 = (f"qpcp_continuation_{n}.pdf" for n in (17, 18, 20, 34, 35))
SOURCE19 = {"S168": (C50_18, 221), "S169": (C51_18, 41), "S170": (C51_18, 18), "S171": (C51_18, 33),
            "S172": (C51_18, 48), "S173": (C50_18, 51), "S174": (C50_18, 107), "S175": (C50_18, 269),
            "S176": (C50_18, 205), "S177": (C50_18, 231), "S178": (C50_18, 105), "S179": (C50_18, 110),
            "S180": (C50_18, 40), "S181": (V17_19, 114), "S182": (V17_19, 85), "S183": (V17_19, 11),
            "S184": (V17_19, 11), "S185": (V17_19, 12), "S186": (V17_19, 163), "S187": (V17_19, 119),
            "S188": (V17_19, 199), "S189": (V17_19, 210), "S190": (IX_19, 23), "S191": (XIII_19, 179),
            "S192": (C17_19, 35), "S193": (C17_19, 164), "S194": (C18_19, 126), "S195": (C20_19, 30),
            "S196": (C20_19, 33), "S197": (C20_19, 64), "S198": (C34_19, 73), "S199": (C34_19, 89),
            "S200": (C35_19, 262)}
# Section 20's sources (volumes admissions batch 3): file and PDF page.
C49_20, VIII_20, XVI_20, NOTE_20 = "qpcp_continuation_49.pdf", "quantum_pcp_continuation_VIII_openai_agents.pdf", \
    "quantum_pcp_continuation_XVI_final.pdf", "qpcp_continuation_40-1.pdf"
C19_20, C22_20, C24_20, C41_20 = (f"qpcp_continuation_{n}.pdf" for n in (19, 22, 24, 41))
SOURCE20 = {"S201": (C49_20, 6), "S202": (C49_20, 80), "S203": (C49_20, 47), "S204": (V17_19, 33),
            "S205": (V17_19, 53), "S206": (V17_19, 209), "S207": (VIII_20, 17), "S208": (VIII_20, 29),
            "S209": (VIII_20, 89), "S210": (VIII_20, 95), "S211": (VIII_20, 109), "S212": (IX_19, 189),
            "S213": (XVI_20, 64), "S214": (C17_19, 144), "S215": (C18_19, 116), "S216": (C18_19, 125),
            "S217": (C19_20, 100), "S218": (C22_20, 15), "S219": (C22_20, 53), "S220": (C24_20, 56),
            "S221": (C34_19, 29), "S222": (C35_19, 185), "S223": (NOTE_20, 10), "S224": (C41_20, 55)}
VOLS18 = {v["file"]: v["sha256"] for v in json.loads((ROOT / "docs" / "volumes" / "index.json").read_text())["volumes"]}
CLASS18 = "from the research volumes; statement reviewed internally; no specialist review"
REVIEW18 = "reviewed internally by an AI agent the maintainer operates; not posted; not independent validation"


# Each source file's volume label, as the records print it after the file name (section 19's files included).
VOLLABEL18 = {C51_18: "Continuation 51", C47_18: "Volume XLVII, Continuation 47",
              C50_18: "the consolidated report after Continuation 49",
              "quantum_pcp_research_volumes_I_VII_openai_agents.pdf": "Volumes I to VII",
              "quantum_pcp_continuation_IX_codex_agents.pdf": "Volume IX",
              "quantum_pcp_continuation_XIII.pdf": "Volume XIII",
              "qpcp_continuation_17.pdf": "Volume XVII, Continuation 17",
              "qpcp_continuation_18.pdf": "Volume XVIII, Continuation 18",
              "qpcp_continuation_20.pdf": "Volume XX, Continuation 20",
              "qpcp_continuation_34.pdf": "Volume XXXIV, Continuation 34",
              "qpcp_continuation_35.pdf": "Volume XXXV, Continuation 35",
              # Section 20's files.
              C49_20: "Volume XLIX, Continuation 49", VIII_20: "Volume VIII", XVI_20: "Volume XVI",
              C19_20: "Volume XIX, Continuation 19", C22_20: "Volume XXII, Continuation 22",
              C24_20: "Volume XXIV, Continuation 24", NOTE_20: "the companion note to Volume XL, Continuation 40-1",
              C41_20: "Volume XLI, Continuation 41"}
# Each volumes-admissions record's section label: the text of its Source row after the volume label, up to the PDF
# page (section 20; all three batches).
SECTION_LABEL = {
    'S134': "A05 \"What a coherent fault can cost\", paragraph \"A band estimate for commuting tests\" (with the footnote on the same page)",
    'S135': "E17 \"A sign that survives auxiliary faults\", paragraph \"No occupation promise\"",
    'S136': "E23 \"Long jumps and rare records\" (first paragraph)",
    'S137': "E24 \"A bounded number of qubits in each term\" (the row and its value)",
    'S138': "A03 \"One pair of qubits for every input qubit\", paragraph \"What can be recovered from four probabilities?\"",
    'S139': "E20 \"Compare the mean to either endpoint\", paragraph \"A centered difference at each visit\" (weights a, c and the law s at the top of the same page)",
    'S140': "E26 \"From rectangles to a linear cost per class\" (first display)",
    'S141': "E17 \"A sign that survives auxiliary faults\", paragraph \"Paying for the matrix\" (s, λ and m ≥ 1, 0 < w ≤ 1 defined on page 109, E16 \"A local comparison for ordered products\", paragraph \"Completing the squares\")",
    'S142': "A04 \"Paying for the encoding on all states\", Theorem 1 (with the following sentence \"Indeed min_{x≥0}(x − t√(kx/2)) = −kt²/8\")",
    'S143': "§3.7 \"Stability check for the local history ceiling under imperfect kernels\", section 1 \"Assumptions and bound\", boxed display (5), with (6) on the same page and (13) (section 4 \"Zero masses and limiting conclusions\") on PDF page 56 (printed 55); hypotheses (1)–(4) on PDF page 54 (printed 53)",
    'S144': "§3.6 \"Arbitrary named clocks with a separate physical unary progress register\", section 5 \"Positive windows and exact zero-window cuts\", displays (10)–(13) (\"All windows have positive mass\")",
    'S145': "§3.6 \"Arbitrary named clocks with a separate physical unary progress register\", section 4 \"One normalized trial for every row, with complex phases retained\", display (9), second inequality (the same bound is repeated as (9) in §3.7, PDF page 55)",
    'S146': "§3.6 \"Arbitrary named clocks with a separate physical unary progress register\", section 4 \"One normalized trial for every row, with complex phases retained\", display (9), first inequality, with the kernel display (7) of section 3 on PDF page 51 (printed 50)",
    'S147': "§3.6 \"Arbitrary named clocks with a separate physical unary progress register\", section 3 \"Progress supplies the same coarse interval fibers\", display (6) and the sentences around it",
    'S148': "P 57 \"Fixed filter strength\", \"A bound from angles between ranges\": the argument after the boxed \"Proposition.\" (the paragraphs \"For two rows isolate A …\" and \"The images by T …\", and the tanh sentence of the last paragraph)",
    'S149': "06 / BENCHMARK DEFINITIONS, \"The tests that are being compared\", first paragraph (header \"V / CONTENTS\"; footer \"Verifier analysis 06\")",
    'S150': "E15 / EXTENSION / NONCOMMUTING OPERATORS, \"When a positive score approximates a filter\", the boxed display and the kernel sentence below it",
    'S151': "C21 / RECONSTRUCTION, \"Balancing the two ends\"",
    'S152': "D14 / PROOF / DISCRETE ROTATIONS, \"Two grids of the same matrix function\", subsection \"A norm estimate independent of local dimension\", display for P₀″",
    'S153': "C13 / A COMMON GRAPH, \"The graph and its expansion estimate\", paragraphs 1 and \"Fourier estimate\"",
    'S154': "E40 / THEOREM 5 / THE ALL-STATE CONCLUSION, \"The scalar offset cancels\", subsection \"A filter of degree below s\"",
    'S155': "33 / THE CUBIC GRAPH, \"Selecting the collective spin\", first paragraph (unnumbered claim; footer \"Spin chains\")",
    'S156': "46 / APPENDIX / LIMITS OF AMPLIFICATION, \"Noise and the spectrum of the mean swap\", second paragraph (unnumbered claim; footer \"Spin chains\")",
    'S157': "09 / SCALAR PROGRAMS, \"How the digits enter the physical tests\", subsection \"Short comparisons can be combined\" (unnumbered display; footer \"Local checks\")",
    'S158': "R 13 \"The logarithm for ordered cutoffs\", boxed statement \"Ordered pinching inequality.\"",
    'S159': "R 06 \"Turning counts into energies\", subsection \"A useful moment inequality\"",
    'S160': "R 21 \"Why two saturating tests suffice\", subsection \"Inside one group\"",
    'S161': "R 18 \"A positive approximation at every energy\", boxed statement \"Uniform comparison.\"",
    'S162': "S 11 \"An oscillating polynomial with no extra zeros\", subsection \"A profile uniform over all weights\"",
    'S163': "Q 26 \"An exponential supply of translations\" (display Z(x) ≤ (1+x)^V e^{−Eg}, g = x²/(1+x)^38)",
    'S164': "R 15 \"A clock with weak long-range couplings\" (with its subsection \"Each individual cut sees a small norm\")",
    'S165': "12 \"Match the low mode without solving the circuit\", table under \"Frequency coordinates\"; corollary on PDF page 24, R 08 \"A bound with no malformed clock words\", display n^{−2}(I − Π_j) ≤ D_j ≤ 2I",
    'S166': "A 05 \"Why repeating a single check saturates\" (display [1 − (1 − 1/a)^{r/2}]𝒫_a ≤ κ_r ≤ 𝒫_r)",
    'S167': "R 17 \"Two ways to disturb the computation\" (displayed inequality 𝔼 W/(b + uW) ≥ μ/(b + u(1 + μ)))",
    'S168': "41 / THE CYCLE MECHANISM ON THE VERIFIER, \"The orders are sharp at the cycle slope\" (unnumbered claim; header \"V / CONTENTS\", footer \"Verifier analysis 41\"); the parameters x = p²η, η = ω²/(1 + ω²), 0 ≤ ω ≤ 1, p ≥ 0 on PDF page 220 (printed 40), 40 / THE CYCLE MECHANISM ON THE VERIFIER, \"The normalization and the wide energy\", subsections \"Wide rotations\" and \"The paid list\"",
    'S169': "B20 / AN INDEPENDENT COMPARISON, \"When violated weight controls energy\" (unnumbered display (1 − r)₊d ≤ λ_min(H) ≤ d)",
    'S170': "A15 / PROOF OF THEOREM 7, \"One channel for every tested support\", subsection \"Then control arbitrary work jointly\"",
    'S171': "B12 / SOUNDNESS, \"Paying for every invalid state\", subsection \"One decoder for every row\" (unnumbered display)",
    'S172': "C04 / LOAD LEVELS, \"A graph with a bounded total price\" (displays P_i = ⌈…⌉, W_i = b_iP_i and ∑_i W_i ≤ 18(k + 1) + 4 =: W_lev)",
    'S173': "Q 04 \"Closed paths and a polynomial bound\", subsection \"A comparison with a matrix ceiling\", display (3) (with (2) on the same page; header \"Q / CONTENTS\", heading \"04 / PROOF OF THEOREM 1\"); λ, m and M from PDF page 50 (printed Q 03), \"A single channel for all low-degree tests\"",
    'S174': "S 08 \"A derivative that is small at low energy\", subsection \"The ordinary depolarization term\", display ‖ℒ(A)‖_∞ ≤ k² (header \"S / CONTENTS\", heading \"08 / ENERGY\"); ℒ defined on PDF page 103 (printed S 04), \"Two ways to move a density matrix\"",
    'S175': "42 / BOUNDED INCIDENCE, \"A qubit exchange estimate\", display (5) and the sentence after it (header \"L / CONTENTS\"; footer \"Local checks 42\")",
    'S176': "25 / THE ORDINARY ENERGY, \"A uniform lower on every symmetry defect\" (unnumbered displays; header \"V / CONTENTS\", footer \"Verifier analysis 25\"); field and group law from PDF page 204 (printed 24), 24 / A WORKED CONSTRUCTION, \"Two noncommuting groups on whole blocks\"",
    'S177': "04 / A TOOL FROM CONTINUATION 45, \"How a small assignment can be consistent\", subsection \"An explicit mixing walk\" (unnumbered claim; header \"L / CONTENTS\", footer \"Local checks 04\")",
    'S178': "S 06 \"Why the two rates work together\" (kicker \"06 / ENTROPY\"), subsection \"A pair inequality\", display (3); the rate R is display (2) on PDF page 104 (S 05), and u, η = 1/u, B = exp(u/2) are set on PDF page 103 (S 04, \"Parameters\")",
    'S179': "S 11 \"An oscillating polynomial with no extra zeros\" (kicker \"11 / SHARPNESS\"), subsection \"Literal comparison family\"",
    'S180': "R 24 \"Two different uses of independent noise\" (kicker \"24 / THE PRICE TRADEOFF\"), subsection \"The number of low levels\"; b, f and Q are defined on PDF page 39 (R 23, \"Changing the basis of the classical count\")",
    'S181': "Volume VI, Lemma 7.7 (Sine-product weights on every even path), with the ratio (10); Section 7.1 \"Longer induced paths and increasing girth\" (running header \"Quantum PCP / Continuation VI\"); the representation argument is Lemma 7.5 on PDF page 113 (printed 17)",
    'S182': "Volume V, Proposition 2.2 (Exact one-parameter spectrum), display (6); Section 2.1 \"A uniform projector comparison\" (running header \"Quantum PCP / Continuation V\"), setting on PDF pages 84–85 (printed 3–4)",
    'S183': "Volume I, Proposition 3.2 (Same-register sequential amplifier), display (8); Section 3.2 \"Sequential testing: a complete elementary bound\" (running header \"QUANTUM PCP / RESEARCH INVESTIGATION\"); B_t is display (4) on PDF page 10 (printed 6)",
    'S184': "Volume I, Proposition 3.3 (An exact disturbance calculation), display (9); Section 3.2 \"Sequential testing: a complete elementary bound\" (running header \"QUANTUM PCP / RESEARCH INVESTIGATION\"); proof ends on PDF page 12 (printed 8); B_t is display (4) on PDF page 10 (printed 6)",
    'S185': "Volume I, Proposition 3.4 (A Pauli-weight obstruction), display (10); Section 3.3 \"Scalar functional calculus does not preserve exact locality\" (running header \"QUANTUM PCP / RESEARCH INVESTIGATION\")",
    'S186': "Volume VI, Proposition 23.2 \"A fixed expectation floor can cause quadratic loss\", displays (84)–(86) (page header \"Quantum PCP / Continuation VI\")",
    'S187': "Volume VI, Lemma 9.2 \"A bounded scalar shift canonicalizes local PSD terms\" (page header \"Quantum PCP / Continuation VI\")",
    'S188': "Volume VII, Lemma 6.2 \"Four-phase maximization\", §6 \"A sharp obstruction for arbitrary phases on stabilizer inputs\" (page header \"Quantum PCP / Continuation VII\")",
    'S189': "Volume VII, Proposition 12.2 \"The two-failure threshold\", displays (27)–(28), with F_min from (26), §12.1 \"A threshold rule incurs an explicit identity shift\" (page header \"Quantum PCP / Continuation VII\")",
    'S190': "Lemma 8.1 \"Maximum-block comparison controls the quadratic sum\", display (13), §8.1 \"A scalar closure inequality\" (constants C, d₀ set at the start of §8 on the same page)",
    'S191': "Proposition 64.5 \"Exact chi-square calculation for noisy records\", §64.3 \"Independent record noise destroys a sparse OR signal\"",
    'S192': "Lemma 7.1 \"A product of positive contractions\", §7.1 \"Two product estimates\"",
    'S193': "Lemma 55.1 \"A dyadic finite-dimensional bound\", §55 \"Uniform finite-patch bounds and a Clifford contrast\"",
    'S194': "Lemma 34.3 (Positive-filter subspace displacement), §34.3 \"An explicit displacement bound for positive local filters\"",
    'S195': "Lemma 7.1 (Real part of a positive-contraction product), §7.1 \"A sharp product bound\", displays (47)–(48)",
    'S196': "Theorem 8.1 (Weighted same-index OR), §8.1 \"Every integer number of copies\", display (54), lower bound",
    'S197': "Theorem 16.1 (Optimized incidence-only comparisons), §16.1 \"The honest flags and a sharp whole-Hamiltonian comparison\", display (127)",
    'S198': "Lemma 10.1 (C505 and C506 v2), §10 \"A sharper floor on the sampled unions\"",
    'S199': "Lemma 12.6 (Disjoint subrelations), §12.5 \"Coherence with a sparse representation in only one basis\"",
    'S200': "Theorem 36.1 (C620, spectral comparison), §36 \"Spectral windows from two double commutators\", second sentence (\"Conversely\")",
    'S201': "Theorem 1.2 (Product comparison), display (1.5); setting in §1.2 \"A product comparison on the unrestricted space\", on PDF page 5",
    'S202': "Proposition 18.1 (Shared parity records), in §18.5 \"A lower bound on what classical sign records can retain\"",
    'S203': "12.4 \"The expected minors\", display (12.4)",
    'S204': "Volume II, Lemma 2.2 (A free projective representation), with U_A, U_B from display (3), §2.1 \"Two rotations with no projective word relation\" (page header \"QUANTUM PCP / CONTINUATION II\")",
    'S205': "Volume III, Lemma 3.4 \"Approximate compression preserves the commutation sign\"",
    'S206': "Volume VII, Proposition 12.1 (Relative rejection under a positive parity rule), display (24), §12 \"Positive Pauli postprocessing does not freely amplify a relative gap\" (page header \"Quantum PCP / Continuation VII\")",
    'S207': "Lemma 3.1 (Balanced signs in a physical Hamming ball), §3 \"The fixed-filter XOR separation has a singleton-hybrid trial\" (Volume VIII)",
    'S208': "Lemma 8.2 (Weighted stability of conditional collision), display (14) (Volume VIII)",
    'S209': "Lemma 33.2 (Isotropic Gram comparison cost), §33.2 \"A product comparison can deteriorate at small injectivity\" (page header \"Quantum PCP / Continuation VIII\")",
    'S210': "Lemma 35.1 (A product-reference distortion lower bound), display (127), §35 \"The code Gram cannot be made nearly product by local metrics\" (page header \"Quantum PCP / Continuation VIII\")",
    'S211': "Lemma 41.1 (Short-path transport of a pair projector), §41.2 \"A general comparison from a graph to an ordered chain\" (page header \"Quantum PCP / Continuation VIII\")",
    'S212': "Lemma C.1 (Concentration of independent binary-group summands), parts 1 and 2, Appendix C \"Simultaneous stabilizer completion without a rank loss\"; part 1 on PDF page 189 (printed 189), part 2 on PDF page 190 (printed 190)",
    'S213': "Lemma 29.1 (One local filtered-kernel vector), display (BP1), §29 \"A Bell-product trial for fixed-locality source terms\" (page header \"Quantum PCP: Continuation XVI\")",
    'S214': "Lemma 48.2 (Support atoms under an absolute spectral bound), displays (204) and (205)",
    'S215': "Lemma 29.1 \"A positive penalty supported on a small component\"",
    'S216': "Lemma 34.1 (Weighted angle-matrix certificate), in §34.1 \"An angle matrix and the actual term weights\"",
    'S217': "Proposition 15.7 (First-neighbor mass bound), display (239), in §15.11.1 \"A linear lower bound for every product-contraction interface\"; Q_r is display (177), on PDF page 77",
    'S218': "Proposition 4.4 \"Rank-one joint-readout criterion\"",
    'S219': "Lemma 14.4",
    'S220': "5.2 \"A safe local root-energy estimate\", display (97); definitions of s, ε_P, ε_Q on PDF page 55",
    'S221': "Lemma 5.5 (Finite transverse Ising gap), in §5.6 \"A uniform gap on each isolated arm\"",
    'S222': "Lemma 25.2 (C591), §25.2 \"Rounding all price classes simultaneously\"",
    'S223': "Lemma 2.2 (Pairwise sampling), §2.3 \"Using all copies without an exponential test list\"",
    'S224': "Proposition 3.1 (The same-space equality diagnostic), Chapter 3",
}



def provenance18_problems(rec, f_, page):
    """The provenance paragraph binds one source: the file with its volume label, and no second, different SHA-256 or
    source page ("PDF page N (printed page", the binding form; other pages it cites as context stay allowed)."""
    out = []
    m_ = re.search(r"^## Provenance\n(.*?)(?=^## )", rec, re.S | re.M)
    prov = m_.group(1) if m_ else ""
    if f"`{f_}` ({VOLLABEL18[f_]}), SHA-256 `{VOLS18[f_]}`" not in prov:
        out.append("the provenance paragraph does not bind the file with its volume label and hash")
    if f"`{f_}` ({VOLLABEL18[f_]})" not in rec.split("## Provenance")[0]:
        out.append("the source row does not name the file with its volume label")
    hashes = set(re.findall(r"\b[0-9a-f]{64}\b", prov))
    if hashes - {VOLS18[f_]}:
        out.append("the provenance paragraph names a second, different SHA-256")
    pages = set(re.findall(r"PDF page (\d+) \(printed page", prov))
    if pages - {str(page)}:
        out.append("the provenance paragraph binds a second, different PDF page")
    out += source_row20_problems(rec, f_, page)
    return out


def source_row20_problems(rec, f_, page, sid=None):
    """Section 20: exactly one Source row; it names the file with its volume label, then the pinned section label,
    then its own PDF page; and, like the provenance paragraph, it names no second, different SHA-256 or source page."""
    rows = [l for l in rec.splitlines() if l.startswith("| Source |")]
    if len(rows) != 1:
        return ["not exactly one Source row"]
    row, out = rows[0], []
    sid = sid or next((k for k, v in SECTION_LABEL.items() if f"`{f_}` ({VOLLABEL18[f_]}), {v}, PDF page {page} (" in row), None)
    if not sid or f"`{f_}` ({VOLLABEL18[f_]}), {SECTION_LABEL[sid]}, PDF page {page} (" not in row:
        out.append("the Source row does not carry its pinned section label before its PDF page")
    if set(re.findall(r"\b[0-9a-f]{64}\b", row)) != {VOLS18[f_]}:
        out.append("the Source row does not name exactly its own SHA-256")
    if set(re.findall(r"PDF page (\d+) \(printed page", row)) - {str(page)}:
        out.append("the Source row binds a second, different PDF page")
    return out


def record18_problems(sid, rec, step):
    """The volumes admissions decision's binding rules for one record and its steps.json entry."""
    f_, page = (SOURCE18 | SOURCE19 | SOURCE20)[sid]
    want = [f"`{f_}`", VOLS18[f_], f"PDF page {page} ", CLASS18, REVIEW18, "**volumes admissions decision**",
            "This step has no `derivedFrom`.", "No novelty or priority is claimed", "outside the contributed admission",
            "not trusted evidence", "## Non-vacuity instance", "## Relationship"]
    out = [t_ for t_ in want if t_ not in rec]
    others = [g for g, h in VOLS18.items() if g != f_ and (g in rec or h in rec)]
    if others:
        out.append(f"names another volume file or hash: {others}")
    if re.search(r"\b[Rr]eview\s+\d|\bREVIEW\d", rec):
        out.append("names a review by number")
    if re.search(r"latex|\.tex\b|cleaned/sources", rec, re.I):
        out.append("cites recovered LaTeX")
    if "derivedFrom" in step:
        out.append("derivedFrom on a volumes-admissions step")
    out += provenance18_problems(rec, f_, page)
    return out


for i in VOLUMES1:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    prob = record18_problems(i, rec, by_id.get(i, {}))
    check(f"18. {i}'s record binds its own source file, hash and page, the class line and the review sentence",
          not prob, prob)
if "S159" in by_id and (ROOT / "admissions" / "S159.md").is_file():
    r_ = (ROOT / "admissions" / "S159.md").read_text()
    neg18 = [("its hash changed", r_.replace(VOLS18[C50_18], "0" * 64), by_id["S159"]),
             ("another page", r_.replace("PDF page 22 ", "PDF page 23 "), by_id["S159"]),
             ("another volume's hash added", r_ + "\n" + VOLS18[C51_18] + "\n", by_id["S159"]),
             ("another volume's file added", r_ + "\n" + C47_18 + "\n", by_id["S159"]),
             ("the class line removed", r_.replace(CLASS18, "statement reviewed internally"), by_id["S159"]),
             ("a review named by number", r_ + "\nSelected by " + " ".join(["review", str(10 ** 7 - 1)]) + ".\n",
              by_id["S159"]),
             ("the recovered LaTeX cited", r_ + "\nSee the LaTeX source.\n", by_id["S159"]),
             ("derivedFrom on the step", r_, {**by_id["S159"], "derivedFrom": {}}),
             ("another volume label", r_.replace("`qpcp_continuation_50-consolidated.pdf` (the consolidated report after "
                                                 "Continuation 49)", "`qpcp_continuation_50-consolidated.pdf` (Continuation 50)"),
              by_id["S159"]),
             ("a second, different hash in the provenance paragraph",
              r_.replace("This step has no `derivedFrom`.", "SHA-256 `" + "1" * 64 + "`. This step has no `derivedFrom`."),
              by_id["S159"]),
             ("a second, different source page in the provenance paragraph",
              r_.replace("This step has no `derivedFrom`.", "Also PDF page 23 (printed page 23). This step has no "
                         "`derivedFrom`."), by_id["S159"])]
    check("18. negative controls: each altered S159 record or step is refused",
          all(record18_problems("S159", r, st) for _, r, st in neg18),
          [n_ for n_, r, st in neg18 if not record18_problems("S159", r, st)])
iss18 = {i: ci.body_for(by_id[i]) for i in VOLUMES1 if i in by_id}
check("18. each volumes-admissions step's issue text carries the class line, and no other step's does",
      len(iss18) == len(VOLUMES1) and all(CLASS18 in b.lower() for b in iss18.values())
      and not [s_["id"] for s_ in steps if s_["id"] not in VOLUMES1 + VOLUMES2 + VOLUMES3 and s_.get("admission")
               and CLASS18 in ci.body_for(s_).lower()])
# The decision page: its instant and cumulative list; MAINTAINERS.md's range.
DEC18 = ROOT / "docs" / "volumes-admissions-decision.html"
dec18 = DEC18.read_text() if DEC18.is_file() else ""
dec18f = re.sub(r"\s+", " ", dec18)


def dec18_ok(d_, maint):
    f_ = re.sub(r"\s+", " ", d_)
    m_ = re.search(r'<span id="decision-volumes-admissions-datetime">(.*?)</span>', f_)
    # The cumulative list as volumes admissions batch 3 (section 20) left it.
    l_ = re.search(r'<p id="admitted-list">Volumes admissions batch 1: S134 to S167\. Volumes admissions batch 2: S168 to '
                   r'S200\. Volumes admissions batch 3: S201 to S224\. This list is cumulative\.</p>', f_)
    return (bool(m_) and m_.group(1) == "2026-12-25 14:40 UTC" and bool(l_) and CLASS18 in re.sub(r"<[^>]+>", "", f_)
            and "has <b>no <code>derivedFrom</code></b>, whatever the volume, Volumes I to VII included" in f_
            and "The PDF is the authority." in re.sub(r"<[^>]+>", "", f_)
            and "Admitted so far (cumulative): S134 to S224." in re.sub(r"\s+", " ", maint))


maint18 = (ROOT / "MAINTAINERS.md").read_text()
check("18. the decision page has its instant, the class line, the derivedFrom and PDF rules and the cumulative list, "
      "and MAINTAINERS.md names the same range", dec18_ok(dec18, maint18))
neg_dec18 = [("the instant changed", dec18.replace("2026-12-25 14:40 UTC", "2026-12-25 14:41 UTC"), maint18),
             ("the list shortened", dec18.replace("S201 to S224. This", "S201 to S223. This"), maint18),
             ("the derivedFrom rule dropped", dec18.replace("Volumes I to VII\n    included", "some volumes"), maint18),
             ("MAINTAINERS.md's range changed", dec18, maint18.replace("(cumulative): S134 to S224.", "(cumulative): S134 to S200."))]
check("18. negative controls: an altered decision page or range is refused",
      all(not dec18_ok(d_, m_) for _, d_, m_ in neg_dec18), [n_ for n_, d_, m_ in neg_dec18 if dec18_ok(d_, m_)])
# The volumes page's three sentences on steps that cite a file under this decision, each pinned whole.
VOL18 = ROOT / "docs" / "volumes.html"
volp18 = re.sub(r"\s+", " ", VOL18.read_text())
SENT18 = [
    (C51_VOLUMES_SENTENCE + '</li> <li id="continuation-51-overlap">'),
    ('<li id="continuation-50-ledger"><b>Not in any volumes ledger.</b> This file is not indexed in any ledger, and no '
     'step has it as its <code>derivedFrom</code> source. Twenty-four steps admitted under the volumes admissions '
     'decision, S148, S149, S155 to S168 and S173 to S180, cite it as their source; see the '
     '<a href="volumes-admissions-decision.html">volumes admissions decision</a>.</li>'),
    ('<li id="volumes-admissions-sources">Some steps admitted under the volumes admissions decision cite these files as '
     'their source; see the <a href="volumes-admissions-decision.html">volumes admissions decision</a>. Citing a file '
     'there changes nothing in this paragraph.</li>')]
check("18. the volumes page carries the three sentences on steps citing a file under this decision",
      all(x in volp18 for x in SENT18), [x[:60] for x in SENT18 if x not in volp18])
neg_vol18 = [("Eighteen changed", volp18.replace("Eighteen steps admitted", "Fourteen steps admitted")),
             ("S168 dropped", volp18.replace("S155 to S168 and", "S155 to S167 and")),
             ("the archive item removed", volp18.replace(SENT18[2], ""))]
check("18. negative controls: an altered volumes-page sentence is refused",
      all(not all(x in v_ for x in SENT18) for _, v_ in neg_vol18),
      [n_ for n_, v_ in neg_vol18 if all(x in v_ for x in SENT18)])
# 19.
check("19. volumes admissions batch 2: S168 to S200 exist, and they are the next ids after S167",
      all(i in by_id for i in VOLUMES2) and "S167" in ids
      and ids[ids.index("S167") + 1:ids.index("S167") + 34] == VOLUMES2, [i for i in VOLUMES2 if i not in by_id])
SECTION19 = "Volumes admissions batch 2: from the published research volumes"
got19 = {i: (by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"], by_id[i]["difficulty"],
             by_id[i].get("exercise")) for i in VOLUMES2 if i in by_id}
want19 = {"S168": ("program-target", "lemma", "gap", 3, None),
          "S169": ("program-target", "lemma", "gap", 3, None),
          "S170": ("library-application", "lemma", "foundations", 2, None),
          "S171": ("library-application", "lemma", "gap", 2, None),
          "S172": ("exercise", "lemma", "locality", 1, True),
          "S173": ("program-target", "lemma", "foundations", 3, None),
          "S174": ("program-target", "lemma", "gap", 3, None),
          "S175": ("program-target", "lemma", "locality", 3, None),
          "S176": ("program-target", "lemma", "gap", 3, None),
          "S177": ("program-target", "program-step", "classical", 3, None),
          "S178": ("program-target", "lemma", "gap", 2, None),
          "S179": ("exercise", "lemma", "classical", 1, True),
          "S180": ("exercise", "lemma", "classical", 1, True),
          "S181": ("program-target", "program-step", "gap", 3, None),
          "S182": ("program-target", "program-step", "gap", 3, None),
          "S183": ("program-target", "program-step", "gap", 3, None),
          "S184": ("library-application", "lemma", "gap", 2, None),
          "S185": ("library-application", "lemma", "locality", 2, None),
          "S186": ("program-target", "lemma", "gap", 3, None),
          "S187": ("program-target", "lemma", "gap", 2, None),
          "S188": ("library-application", "lemma", "classical", 2, None),
          "S189": ("library-application", "lemma", "gap", 2, None),
          "S190": ("library-application", "lemma", "classical", 2, None),
          "S191": ("library-application", "lemma", "gap", 2, None),
          "S192": ("program-target", "lemma", "gap", 2, None),
          "S193": ("library-application", "lemma", "gap", 2, None),
          "S194": ("program-target", "lemma", "locality", 2, None),
          "S195": ("program-target", "lemma", "gap", 3, None),
          "S196": ("program-target", "program-step", "gap", 3, None),
          "S197": ("program-target", "program-step", "locality", 3, None),
          "S198": ("program-target", "program-step", "gap", 3, None),
          "S199": ("program-target", "lemma", "foundations", 3, None),
          "S200": ("library-application", "lemma", "foundations", 3, None)}
check("19. volumes admissions batch 2: the recommended kinds, classes, programs, difficulties and exercise flags",
      got19 == want19, {i: got19.get(i) for i in VOLUMES2 if got19.get(i) != want19[i]})
check("19. volumes admissions batch 2: its own section; no deps, background, label or derivedFrom; a valid record",
      all(i in by_id and by_id[i]["section"] == SECTION19 and by_id[i]["deps"] == [] and not by_id[i].get("background")
          and "label" not in by_id[i] and "derivedFrom" not in by_id[i]
          and bs.admission_of(by_id[i], ROOT) is not None for i in VOLUMES2),
      [i for i in VOLUMES2 if i in by_id and (by_id[i]["section"] != SECTION19 or "derivedFrom" in by_id[i])])
for i in VOLUMES2:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    prob = record18_problems(i, rec, by_id.get(i, {}))
    check(f"19. {i}'s record binds its own source file with its volume label, hash and page, the class line and the "
          "review sentence, and no second hash or source page", not prob, prob)
check("19. the volumes-admissions records of batch 1 also bind their volume label and one hash and source page",
      all(not provenance18_problems((ROOT / "admissions" / f"{i}.md").read_text(), *SOURCE18[i]) for i in VOLUMES1),
      [i for i in VOLUMES1 if provenance18_problems((ROOT / "admissions" / f"{i}.md").read_text(), *SOURCE18[i])])
iss19 = {i: ci.body_for(by_id[i]) for i in VOLUMES2 if i in by_id}
check("19. each batch 2 step's issue text carries the class line",
      len(iss19) == len(VOLUMES2) and all(CLASS18 in b.lower() for b in iss19.values()))
# The decision page: the dated update line, and three sentences of what it does not do, each pinned whole.
UPDATE19 = ('<p id="decision-volumes-admissions-update-2">Updated on <span '
            'id="decision-volumes-admissions-update-2-datetime">2026-12-26 15:39 UTC</span>: volumes admissions batch 2 added to '
            'the cumulative list.</p>')
DEC_SENT19 = ["This decision admits nothing by itself.", "<li>It opens no route for contributors.</li>",
              "<li>It is not a decision about the correctness of any volume.</li>"]


def dec19_ok(d_):
    f_ = re.sub(r"\s+", " ", d_)
    return UPDATE19 in f_ and all(f_.count(x) == 1 for x in DEC_SENT19)


check("19. the decision page has the dated batch 2 update line and its three sentences on what it does not do",
      dec19_ok(dec18), [x for x in [UPDATE19] + DEC_SENT19 if x not in dec18f])
neg_dec19 = [("the update instant changed", dec18.replace("2026-12-26 15:39 UTC", "2026-12-27 00:00 UTC")),
             ("the update line removed", re.sub(r'<p id="decision-volumes-admissions-update-2">.*?</p>', "", dec18, flags=re.S)),
             ("admits something by itself", dec18.replace("This decision admits nothing by itself.",
                                                          "This decision admits these steps by itself.")),
             ("a route opened", dec18.replace("It opens no route for contributors.",
                                              "It opens a route for contributors.")),
             ("a correctness decision", dec18.replace("It is not a decision about the correctness of any volume.",
                                                      "It is a decision about the correctness of some volumes.")),
             ("a sentence repeated", dec18.replace("<li>It opens no route for contributors.</li>",
                                                   "<li>It opens no route for contributors.</li>"
                                                   "<li>It opens no route for contributors.</li>"))]
check("19. negative controls: an altered update line or sentence is refused",
      all(not dec19_ok(d_) for _, d_ in neg_dec19), [n_ for n_, d_ in neg_dec19 if dec19_ok(d_)])
# 20.
check("20. volumes admissions batch 3: S201 to S224 exist, and they are the next ids after S200",
      all(i in by_id for i in VOLUMES3) and "S200" in ids
      and ids[ids.index("S200") + 1:ids.index("S200") + 25] == VOLUMES3, [i for i in VOLUMES3 if i not in by_id])
SECTION20 = "Volumes admissions batch 3: from the published research volumes"
got20 = {i: (by_id[i]["admission"]["kind"], by_id[i]["admission"]["class"], by_id[i]["program"], by_id[i]["difficulty"],
             by_id[i].get("exercise")) for i in VOLUMES3 if i in by_id}
want20 = {
          "S201": ("program-target", "lemma", "gap", 3, None),
          "S202": ("program-target", "lemma", "classical", 3, None),
          "S203": ("library-application", "lemma", "foundations", 3, None),
          "S204": ("library-application", "lemma", "foundations", 2, None),
          "S205": ("exercise", "lemma", "foundations", 1, True),
          "S206": ("exercise", "lemma", "classical", 1, True),
          "S207": ("library-application", "lemma", "classical", 3, None),
          "S208": ("exercise", "lemma", "classical", 1, True),
          "S209": ("library-application", "lemma", "gap", 2, None),
          "S210": ("exercise", "lemma", "gap", 1, True),
          "S211": ("program-target", "lemma", "gap", 3, None),
          "S212": ("library-application", "lemma", "classical", 3, None),
          "S213": ("library-application", "lemma", "gap", 2, None),
          "S214": ("program-target", "lemma", "gap", 2, None),
          "S215": ("library-application", "lemma", "gap", 2, None),
          "S216": ("program-target", "lemma", "gap", 3, None),
          "S217": ("program-target", "lemma", "locality", 2, None),
          "S218": ("library-application", "lemma", "foundations", 2, None),
          "S219": ("exercise", "lemma", "locality", 1, True),
          "S220": ("library-application", "lemma", "gap", 2, None),
          "S221": ("program-target", "lemma", "gap", 3, None),
          "S222": ("program-target", "lemma", "classical", 3, None),
          "S223": ("program-target", "program-step", "gap", 3, None),
          "S224": ("program-target", "lemma", "locality", 3, None)}
check("20. volumes admissions batch 3: the recommended kinds, classes, programs, difficulties and exercise flags",
      got20 == want20, {i: got20.get(i) for i in VOLUMES3 if got20.get(i) != want20[i]})
check("20. volumes admissions batch 3: its own section; no deps, background, label or derivedFrom; a valid record",
      all(i in by_id and by_id[i]["section"] == SECTION20 and by_id[i]["deps"] == [] and not by_id[i].get("background")
          and "label" not in by_id[i] and "derivedFrom" not in by_id[i]
          and bs.admission_of(by_id[i], ROOT) is not None for i in VOLUMES3),
      [i for i in VOLUMES3 if i in by_id and (by_id[i]["section"] != SECTION20 or "derivedFrom" in by_id[i])])
for i in VOLUMES3:
    rec = (ROOT / "admissions" / f"{i}.md").read_text() if (ROOT / "admissions" / f"{i}.md").is_file() else ""
    prob = record18_problems(i, rec, by_id.get(i, {}))
    check(f"20. {i}'s record binds its own source file with its volume label, hash and page, the class line and the "
          "review sentence, and no second hash or source page", not prob, prob)
ALL_VOL = {**SOURCE18, **SOURCE19, **SOURCE20}
check("20. every volumes-admissions record (all three batches) has one Source row with its pinned section label, "
      "its own SHA-256 and its own source page, and no other",
      set(SECTION_LABEL) == set(ALL_VOL)
      and all(not source_row20_problems((ROOT / "admissions" / f"{i}.md").read_text(), *ALL_VOL[i], sid=i) for i in ALL_VOL),
      [i for i in ALL_VOL if source_row20_problems((ROOT / "admissions" / f"{i}.md").read_text(), *ALL_VOL[i], sid=i)])
if (ROOT / "admissions" / "S213.md").is_file():
    r20 = (ROOT / "admissions" / "S213.md").read_text()
    row20 = next(l for l in r20.splitlines() if l.startswith("| Source |"))
    neg20 = [("the section label altered", r20.replace(row20, row20.replace("Lemma 29.1", "Lemma 29.2"))),
             ("a second, different SHA-256 in the Source row", r20.replace(row20, row20 + " also `" + "2" * 64 + "`")),
             ("a second, different source page in the Source row",
              r20.replace(row20, row20.replace(", SHA-256", "; PDF page 65 (printed page 64), SHA-256"))),
             ("a second Source row", r20 + "\n" + row20 + "\n"),
             ("the Source row's hash replaced", r20.replace(row20, row20.replace(VOLS18[XVI_20], "3" * 64)))]
    check("20. negative controls: an altered or doubled Source row is refused",
          all(source_row20_problems(r, XVI_20, 64, sid="S213") for _, r in neg20),
          [n_ for n_, r in neg20 if not source_row20_problems(r, XVI_20, 64, sid="S213")])
iss20 = {i: ci.body_for(by_id[i]) for i in VOLUMES3 if i in by_id}
check("20. each batch 3 step's issue text carries the class line",
      len(iss20) == len(VOLUMES3) and all(CLASS18 in b.lower() for b in iss20.values()))
UPDATE20_RE = (r'<p id="decision-volumes-admissions-update-3">Updated on <span '
               r'id="decision-volumes-admissions-update-3-datetime">(2026-12-27 \d\d:\d\d UTC)</span>: volumes admissions '
               r'batch 3 added to the cumulative list\.</p>')
UPDATE20 = "2026-12-27 00:54 UTC"


def dec20_ok(d_):
    m_ = re.search(UPDATE20_RE, re.sub(r"\s+", " ", d_))
    return bool(m_) and m_.group(1) == UPDATE20 and dec19_ok(d_)


check("20. the decision page has the dated batch 3 update line, after batch 2's", dec20_ok(dec18))
neg_dec20 = [("the update instant changed", dec18.replace(UPDATE20, "2026-12-27 23:59 UTC")),
             ("the update line removed", re.sub(r'<p id="decision-volumes-admissions-update-3">.*?</p>', "", dec18, flags=re.S)),
             ("batch 2's line removed", re.sub(r'<p id="decision-volumes-admissions-update-2">.*?</p>', "", dec18, flags=re.S))]
check("20. negative controls: an altered or missing update line is refused",
      all(not dec20_ok(d_) for _, d_ in neg_dec20), [n_ for n_, d_ in neg_dec20 if dec20_ok(d_)])
check("20. the admitted kinds: 22 exercise, 54 library application, 64 program target; classes 114 lemma, "
      "26 program-step; 29 exercise-flagged; 200 steps",
      kinds == {"exercise": 22, "library-application": 54, "program-target": 64}
      and classes == {"lemma": 114, "program-step": 26}
      and sum(1 for s in steps if s.get("exercise") is True) == 29 and len(steps) == 200,
      (kinds, classes, sum(1 for s in steps if s.get("exercise") is True), len(steps)))

print()
print(f"{len(failures)} failed" if failures else "all passed")
sys.exit(1 if failures else 0)
