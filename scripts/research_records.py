#!/usr/bin/env python3
"""The form check of every file under research/ in a proposed tree, and the narrow schema of §8 decision records.

    research_records.py check [--root <repo>] [--rev <commit>]     (default: the current directory, HEAD)
    research_records.py decision <path-in-repository> <file>       (one §8 decision record, form only)

WHY. The 5 December amendment (#160, §8 and §10.7) requires maintainer-added research and definition decision
records to be validated by the form checker on the records themselves, not merely by tests of the validator, before
any is published. check.yml runs `check` on the maintainer pull-request route, inside the required `check`: it
enumerates the WHOLE proposed tree under research/ (not the diff), so a multi-file pull request cannot route a
record around it, and it fails on any file it does not support.

WHAT IS UNDER research/, EXPLICITLY (every file is one of these, or the check fails):
  1. research/<type>/<id>.r<n>.json for a type research_form.py knows: validated by research_form.validate on the
     file's actual bytes (the contributor research route adds these, one at a time).
  2. research/decisions/<id>.r<n>.json: a §8 decision record, validated by the schema below on its actual bytes.
  3. LEGACY: the four Markdown files named in LEGACY, each at its exact path AND exact blob. They are
     an archive map, one note and two reports on checked citations, published before this check; they are not §8 decision records and
     are not converted or claimed to pass a JSON form check. A change to one, or any other file (another Markdown
     file, a decision record with another suffix, a symbolic link, a submodule, an executable), is REJECTED, never
     skipped.
Each file is read from Git as a bounded blob (at most the record size limit + 1), as inert data: never imported,
run or followed. Reporting is total: one line per file and one summary line, exit 0 only when nothing is rejected.
An empty set reports `0 records checked`.

THE §8 DECISION RECORD (schema qpcp-decision/1; form only). A passing form is never a qualified person's sign-off,
never a judgement of suitability, and never authority: unknown or conflicted authority is recorded as `pending`.
  {"schema": "qpcp-decision/1", "type": "decision", "id", "revision",
   "kind": "definition" | "research",
   "state": "queued" | "selected-for-work" | "judged-suitable" | "not-suitable" | "pending",
   "subject": {"ref": "<type>/<id>.r<n>", "blob": "<40 hex>" (optional)},   the exact request revision (and blob)
   "decider": {"account": "<numeric id>", "role": "maintainer" | "delegate" | "qualified-person"},
   "authorization": prose, "date": "YYYY-MM-DDTHH:MM:SSZ" (exactly that UTC spelling, and a real calendar instant), "scope": prose, "conflicts": prose,
   "confirmation": {"kind": "comment", "url": "https://github.com/..."}         the decider's confirming comment
                 | {"kind": "declared-only", "note": prose},                    or explicitly declared only
   "basis": prose (required for judged-suitable and not-suitable)}
  - a definition decision names a definition-request revision (a request is not its own suitability decision);
  - judged-suitable and not-suitable need the decider's role `qualified-person` and a basis (§8: only an identified
    qualified person judges suitability), and a confirming comment, not declared-only;
  - any other key, type or state is rejected.
"""
import importlib.util
import re
import subprocess
import sys
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("research_form", ROOT / "scripts" / "research_form.py")
form = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(form)
FormError = form.FormError

SCHEMA = "qpcp-decision/1"
DECISION_PATH = re.compile(r"^research/decisions/([a-z0-9][a-z0-9-]{0,63})\.r([1-9][0-9]{0,3})\.json$")
KINDS = ("definition", "research")
STATES = ("queued", "selected-for-work", "judged-suitable", "not-suitable", "pending")
JUDGEMENTS = ("judged-suitable", "not-suitable")
ROLES = ("maintainer", "delegate", "qualified-person")
INSTANT = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")
COMMENT_URL = re.compile(r"^https://github\.com/[A-Za-z0-9-]{1,39}/[A-Za-z0-9._-]{1,100}/(issues|pull)/[1-9][0-9]{0,9}"
                         r"#issuecomment-[1-9][0-9]{0,19}$")
# The legacy research files on main when this check was introduced: exact path and exact blob. Not converted.
LEGACY = {
    "research/checks/product-states-2-C1.md": "a644e08537298529cfcb56e1a73c0ae630903a2d",
    "research/checks/product-states-2-C3.md": "e34541e1a57a78686e1faf3f29048c8e6819a7fe",
    "research/map/product-states.md": "634da97a152561eb960ef1a2b3019eea97ef70a2",
    "research/notes/N1.md": "4dade886a16691b4ade454edeb7f676eaa0c187c",
}


def validate_decision(path, data):
    """The record, if `data` is a valid §8 decision record for repository path `path`; FormError otherwise."""
    m = DECISION_PATH.fullmatch(path)
    if not m:
        raise FormError("the path is not research/decisions/<id>.r<revision>.json")
    r = form.parse(data)
    if not isinstance(r, dict):
        raise FormError("the record is not an object")
    if r.get("schema") != SCHEMA:
        raise FormError(f"`schema` must be {SCHEMA}")
    if r.get("type") != "decision":
        raise FormError("`type` must be `decision`; another decision type is not supported here")
    form.integer(r.get("revision"), "revision", 1, 9999)
    if r.get("id") != m.group(1) or r.get("revision") != int(m.group(2)):
        raise FormError("the id and revision must be those of the path")
    form.keys(r, ["schema", "type", "id", "revision", "kind", "state", "subject", "decider", "authorization", "date",
                  "scope", "conflicts", "confirmation"], ["basis"])
    form.enum(r["kind"], "kind", KINDS)
    form.enum(r["state"], "state", STATES)
    form.keys(r["subject"], ["ref"], ["blob"], what="subject")
    form.ref(r["subject"]["ref"], "subject.ref")
    if "blob" in r["subject"]:
        form.string(r["subject"]["blob"], "subject.blob", 40, form.HEX40)
    if r["kind"] == "definition" and not r["subject"]["ref"].startswith("definition-request/"):
        raise FormError("a definition decision names the exact definition-request revision it decides")
    form.keys(r["decider"], ["account", "role"], what="decider")
    form.string(r["decider"]["account"], "decider.account", 20, form.ACCOUNT_RE)
    form.enum(r["decider"]["role"], "decider.role", ROLES)
    form.string(r["authorization"], "authorization", 2000, prose=True)
    form.string(r["date"], "date", 20, INSTANT)
    try:
        datetime.strptime(r["date"], "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        raise FormError("`date` is not a real calendar instant (UTC, YYYY-MM-DDTHH:MM:SSZ)") from None
    form.string(r["scope"], "scope", 2000, prose=True)
    form.string(r["conflicts"], "conflicts", 2000, prose=True)
    c = r["confirmation"]
    if not isinstance(c, dict) or c.get("kind") not in ("comment", "declared-only"):
        raise FormError("`confirmation` is the decider's confirming comment or explicitly declared-only")
    if c["kind"] == "comment":
        form.keys(c, ["kind", "url"], what="confirmation")
        form.string(c["url"], "confirmation.url", 300, COMMENT_URL)
    else:
        form.keys(c, ["kind", "note"], what="confirmation")
        form.string(c["note"], "confirmation.note", 1000, prose=True)
    if r["state"] in JUDGEMENTS:
        if r["decider"]["role"] != "qualified-person":
            raise FormError("only an identified qualified person judges suitability (§8); otherwise the state is pending")
        if "basis" not in r:
            raise FormError("a suitability judgement states its basis")
        if c["kind"] != "comment":
            raise FormError("a suitability judgement is bound to the qualified person's own confirming comment")
    if "basis" in r:
        form.string(r["basis"], "basis", 4000, prose=True)
    return r


def _git(root, *args):
    p = subprocess.run(["git", "-C", str(root), *args], capture_output=True)
    if p.returncode != 0:
        raise RuntimeError(f"git {args[0]} failed")
    return p.stdout


def entries(root, rev):
    """[(mode, type, object id, path)] for every entry under research/ in `rev`'s tree (recursive, NUL-separated)."""
    out = []
    for item in _git(root, "ls-tree", "-r", "-z", "--full-tree", rev, "--", "research").split(b"\0"):
        if not item:
            continue
        meta, _, name = item.partition(b"\t")
        mode, kind, oid = meta.decode().split(" ")
        out.append((mode, kind, oid, name.decode("utf-8", "replace")))
    return out


def blob(root, oid, limit):
    p = subprocess.Popen(["git", "-C", str(root), "cat-file", "blob", oid], stdout=subprocess.PIPE)
    data = p.stdout.read(limit + 1)
    p.stdout.close()
    p.wait()
    return data


def judge(root, rev):
    """(lines, counts) for the tree: one line per file; counts of checked, legacy and rejected."""
    lines, n = [], {"decision": 0, "research": 0, "legacy": 0, "rejected": 0}
    for mode, kind, oid, path in entries(root, rev):
        def reject(why):
            n["rejected"] += 1
            lines.append(f"REJECTED: {form.safe_line(path, 160)}: {why}")
        if mode != "100644" or kind != "blob":
            reject(f"not a regular file (mode {mode}, {kind}); only regular files are records")
            continue
        if path in LEGACY:
            if oid == LEGACY[path]:
                n["legacy"] += 1
                lines.append(f"LEGACY (named, not a §8 decision record, not checked): {path}")
            else:
                reject("a legacy file may not change: it is kept as it was, never converted or reused")
            continue
        try:
            if DECISION_PATH.fullmatch(path):
                r = validate_decision(path, blob(root, oid, form.MAX_BYTES))
                n["decision"] += 1
                lines.append(f"CHECKED: §8 decision {r['id']} r{r['revision']} ({r['kind']}, {r['state']})")
            elif form.PATH_RE.fullmatch(path):
                r = form.validate(path, blob(root, oid, form.MAX_BYTES))
                n["research"] += 1
                lines.append(f"CHECKED: research {r['type']} {r['id']} r{r['revision']}")
            else:
                reject("not a supported record path (research/<type>/<id>.r<n>.json, research/decisions/<id>.r<n>.json "
                       "or a named legacy file)")
        except FormError as e:
            reject(form.safe_line(str(e), 240))
    return lines, n


def main(argv):
    args = argv[1:]
    if args[:1] == ["decision"] and len(args) == 3:
        try:
            with open(args[2], "rb") as f:
                r = validate_decision(args[1], f.read(form.MAX_BYTES + 1))
            print(form.safe_line(f"ACCEPTED: §8 decision {r['id']} r{r['revision']} (form only)"))
            return 0
        except (FormError, OSError) as e:
            print(form.safe_line(f"REJECTED: {e}"))
            return 1
    if args[:1] == ["check"]:
        root, rev, rest = Path.cwd(), "HEAD", args[1:]
        while rest:
            if rest[0] == "--root" and len(rest) > 1:
                root, rest = Path(rest[1]), rest[2:]
            elif rest[0] == "--rev" and len(rest) > 1 and re.fullmatch(r"[0-9a-f]{40}|HEAD", rest[1]):
                rev, rest = rest[1], rest[2:]
            else:
                print(__doc__)
                return 2
        try:
            lines, n = judge(root, rev)
        except Exception as e:  # noqa: BLE001 - reporting is total; an unreadable tree fails the check
            print(f"REJECTED: the tree could not be read ({type(e).__name__})")
            return 1
        for line in lines:
            print(line)
        checked = n["decision"] + n["research"]
        print(f"{checked} records checked ({n['decision']} §8 decision, {n['research']} research); "
              f"{n['legacy']} legacy files named, not checked; {n['rejected']} rejected")
        return 1 if n["rejected"] else 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
