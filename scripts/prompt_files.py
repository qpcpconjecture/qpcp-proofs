#!/usr/bin/env python3
"""The Join page's prompts as plain text at fixed addresses, docs/prompts/*.txt.

Generated from the page's pinned text (docs/agents.html), never written by hand:

  quick.txt                         what the quick prompt's Copy button copies: its <pre> as it stands.
  longer-session.txt                the longer prompt's <pre> as it stands (the template, with every budget and both
                                    posting lines, for a reader to choose); the Copy button never copies it unedited.
  longer-session-30min-ask.txt      what the longer prompt's Copy button copies with "30 minutes" and "Ask me before
                                    each post" chosen.

The two copies are made by running the page's own scripts (the text the Copy buttons put on the clipboard, and the
click handlers) under node or macOS's jsc, with a stand-in for the few page elements they read, pressing each button
and taking what reaches the clipboard. Each file is exactly that text, with no newline added.
tests/test_prompt_files.py checks the files against the page.

    python3 -I scripts/prompt_files.py render            print the three files' names and SHA-256
    python3 -I scripts/prompt_files.py render --write    write docs/prompts/*.txt
"""
import hashlib
import html
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGE = ROOT / "docs" / "agents.html"
OUT = ROOT / "docs" / "prompts"
SITE = "https://qpcpconjecture.github.io/qpcp-proofs/prompts/"
FILES = ("quick.txt", "longer-session.txt", "longer-session-30min-ask.txt")
BUDGET, POSTING = "30 minutes", "ask"


class Fault(Exception):
    pass


def runtime():
    for c in ("node", "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"):
        found = shutil.which(c) if "/" not in c else (c if Path(c).exists() else None)
        if found:
            return found
    return None


def pre(page, name):
    """A prompt as the page shows it: its <pre> text, entities decoded (what a reader's hand selection copies)."""
    m = re.findall(rf'<pre id="{name}">(.*?)</pre>', page, re.S)
    if len(m) != 1:
        raise Fault(f"the page does not have exactly one <pre id=\"{name}\">")
    return html.unescape(m[0])


DOM = r"""
var window = {isSecureContext: true}, ELS = {}, CHECKED = null, CLIP = [];
function El(id) { this.id = id; this.hidden = true; this.textContent = ""; this.value = ""; this.on = null; }
El.prototype.addEventListener = function (ev, f) { if (ev === "click") this.on = f; };
var document = {
  getElementById: function (id) { return ELS[id] || (ELS[id] = new El(id)); },
  querySelector: function (s) { if (s !== 'input[name="long-posting"]:checked') throw new Error("selector " + s); return CHECKED; }
};
var navigator = {clipboard: {writeText: function (t) { CLIP.push(t); return {then: function (ok) { ok(); }}; }}};
function setTimeout() { return 0; }
function clearTimeout() {}
"""


def pressed(page, budget=BUDGET, posting=POSTING):
    """What the page's two Copy buttons put on the clipboard: {"quick": text, "long": text}, with the given budget and
    posting choice set; Fault if the scripts do not run or a button copies nothing."""
    rt = runtime()
    if rt is None:
        raise Fault("no JavaScript runtime (node, or macOS's jsc)")
    data = re.findall(r"<script>\n(// The text the Copy buttons.*?)</script>", page, re.S)
    wiring = re.findall(r"<script>\n(// Copy buttons:.*?)</script>", page, re.S)
    if len(data) != 1 or len(wiring) != 1:
        raise Fault("the page's copy scripts are not where expected")
    harness = (DOM
               + "ELS['long-session-prompt'] = new El('long-session-prompt'); ELS['long-session-prompt'].textContent = "
               + json.dumps(pre(page, "long-session-prompt")) + ";\n"
               + "ELS['agent-prompt'] = new El('agent-prompt'); ELS['agent-prompt'].textContent = "
               + json.dumps(pre(page, "agent-prompt")) + ";\n"
               + data[0] + "\n" + wiring[0] + "\n"
               + "var out = {};\ntry {\n"
               + "  document.getElementById('long-budget').value = " + json.dumps(budget) + "; CHECKED = {value: " + json.dumps(posting) + "};\n"
               + "  CLIP = []; document.getElementById('long-copy').on(); out.long = CLIP.length === 1 ? CLIP[0] : null;\n"
               + "  CLIP = []; document.getElementById('quick-copy').on(); out.quick = CLIP.length === 1 ? CLIP[0] : null;\n"
               + "} catch (e) { out.error = String(e); }\n"
               + "var s = JSON.stringify(out);\nif (typeof console !== 'undefined' && console.log) console.log(s); else print(s);\n")
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "press.js"
        f.write_text(harness)
        r = subprocess.run([rt, str(f)], capture_output=True, text=True, timeout=60, cwd=tmp)
    try:
        out = json.loads(r.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        raise Fault("the page's copy scripts did not run: " + (r.stderr or r.stdout)[-300:])
    if out.get("error") or not isinstance(out.get("quick"), str) or not isinstance(out.get("long"), str):
        raise Fault("a Copy button copied nothing: " + str(out.get("error")))
    return out


def build(page=None):
    page = page if page is not None else PAGE.read_text()
    got = pressed(page)
    return {"quick.txt": got["quick"], "longer-session.txt": pre(page, "long-session-prompt"),
            "longer-session-30min-ask.txt": got["long"]}


def main(argv):
    if not argv or argv[0] != "render":
        print(__doc__, file=sys.stderr)
        return 2
    try:
        files = build()
    except Fault as e:
        print(f"prompt_files: {e}", file=sys.stderr)
        return 1
    for name in FILES:
        b = files[name].encode()
        if "--write" in argv:
            OUT.mkdir(exist_ok=True)
            (OUT / name).write_bytes(b)
        print(f"{SITE}{name}  {len(b)} bytes  SHA-256 {hashlib.sha256(b).hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
