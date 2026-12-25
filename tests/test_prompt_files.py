#!/usr/bin/env python3
"""The Join page's prompts as plain text at fixed addresses (docs/prompts/*.txt, scripts/prompt_files.py).

    python3 -I tests/test_prompt_files.py

  1. Exactly three files in docs/prompts: quick.txt, longer-session.txt, longer-session-30min-ask.txt.
  2. Each equals what the page gives, byte for byte, no newline added: quick.txt and longer-session-30min-ask.txt are
     what the page's own Copy buttons put on the clipboard (the page's scripts run under node or macOS's jsc, the
     buttons pressed, with 30 minutes and "ask" chosen for the longer one); longer-session.txt is the longer prompt's
     <pre> as it stands. Independently of the page's script: the 30-minute file is the template with the budget line
     set and exactly three lines removed, keeping "Ask me before each post." and not the line that allows posting
     without asking.
  3. The home page's line for an AI agent is "Open .../prompts/longer-session-30min-ask.txt and follow it.", and the
     file it names exists.
  4. The Join page links all three files; START.md gives the 30-minute file's full address and names the other two.
  Negative cases, on in-memory copies, show that each check can fail.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import prompt_files as pf  # noqa: E402

FAILS = []


def check(desc, okay, detail=""):
    print(("ok   " if okay else "FAIL ") + desc + ("" if okay else f"\n     {detail}"))
    if not okay:
        FAILS.append(desc)


SITE = "https://qpcpconjecture.github.io/qpcp-proofs/prompts/"
LINE = f"Open {SITE}longer-session-30min-ask.txt and follow it."
ASK = "Ask me before each post."
MAY = "You may post notes and checks in Discussions without asking me each time."
DROPPED = ("If the line above is unedited, use 30 minutes.", MAY,
           "If both posting lines (ask first, or post without asking) are left in, or neither, ask me before each post.")


def file_problems(files, page):
    """files: name -> bytes as on disk."""
    out = []
    if sorted(files) != sorted(pf.FILES):
        out.append(f"1. docs/prompts holds {sorted(files)}, not the three files")
    try:
        got = pf.pressed(page)
    except pf.Fault as e:
        return out + [f"2. the page's copy buttons did not run: {e}"]
    want = {"quick.txt": got["quick"], "longer-session.txt": pf.pre(page, "long-session-prompt"),
            "longer-session-30min-ask.txt": got["long"]}
    for name, text in want.items():
        if files.get(name) != text.encode():
            out.append(f"2. {name} is not what the page gives")
    template = pf.pre(page, "long-session-prompt").split("\n")
    model = ["Time budget for this session: 30 minutes"] + [l for l in template[1:] if l not in DROPPED]
    ask = (files.get("longer-session-30min-ask.txt") or b"").decode("utf-8", "replace")
    lines = ask.split("\n")
    if ask != "\n".join(model) or len(lines) != len(template) - 3 or lines.count(ASK) != 1 or MAY in lines:
        out.append("2. the 30-minute file is not the template with only the budget set and three lines removed, asking first")
    if (files.get("quick.txt") or b"").decode("utf-8", "replace") != pf.pre(page, "agent-prompt"):
        out.append("2. quick.txt is not the quick prompt as the page shows it")
    return out


def link_problems(index, agents, start, files):
    out = []
    m = re.findall(r'<pre id="agent-line">(.*?)</pre>', index, re.S)
    if m != [LINE]:
        out.append("3. the home page's line for an AI agent is not the one pointing at the 30-minute file")
    named = re.findall(re.escape(SITE) + r"([\w.-]+\.txt)", "".join(m))
    if not named or any(n not in files for n in named):
        out.append("3. the home page's line names a file that does not exist")
    for name in pf.FILES:
        if agents.count(f'<a href="prompts/{name}">') != 1:
            out.append(f"4. the Join page does not link prompts/{name}")
    if SITE + "longer-session-30min-ask.txt" not in start or not all(f"prompts/{n}" in start for n in pf.FILES):
        out.append("4. START.md does not give the 30-minute file's address and name the other two")
    return out


PAGE = pf.PAGE.read_text()
FILES = {p.name: p.read_bytes() for p in (ROOT / "docs" / "prompts").iterdir()} if (ROOT / "docs" / "prompts").is_dir() else {}
INDEX = (ROOT / "docs" / "index.html").read_text()
START = (ROOT / "START.md").read_text()
print("The prompts as plain text (docs/prompts)")
real = file_problems(FILES, PAGE)
check("1-2. the three files are exactly what the page and its Copy buttons give", not real, real)
real = link_problems(INDEX, PAGE, START, FILES)
check("3-4. the home page's line, the Join page and START.md point at them", not real, real)

_ask = FILES.get("longer-session-30min-ask.txt", b"")
for label, files, page in (
        ("a hand edit to quick.txt", dict(FILES, **{"quick.txt": FILES.get("quick.txt", b"") + b"\nBe brief."}), PAGE),
        ("a trailing newline added", dict(FILES, **{"longer-session.txt": FILES.get("longer-session.txt", b"") + b"\n"}), PAGE),
        ("the 30-minute file allowing posts without asking", dict(FILES, **{"longer-session-30min-ask.txt": _ask.replace(ASK.encode(), MAY.encode(), 1)}), PAGE),
        ("the 30-minute file with a 10-hour budget", dict(FILES, **{"longer-session-30min-ask.txt": _ask.replace(b": 30 minutes", b": 10 hours", 1)}), PAGE),
        ("a file missing", {k: v for k, v in FILES.items() if k != "quick.txt"}, PAGE),
        ("an extra file", dict(FILES, **{"other.txt": b"x"}), PAGE),
        ("the page's prompt changed but the files not", FILES, PAGE.replace("Limits:\n", "Limits:\nBe brief.\n", 1)),
        ("the page's copy defaulting to posting without asking", FILES, PAGE.replace("chosen ? chosen.value : null", '"may"', 1))):
    check(f"negative: {label} fails", (files, page) != (FILES, PAGE) and bool(file_problems(files, page)))
for label, args in (
        ("the home line pointing at the template", (INDEX.replace("-30min-ask.txt and", ".txt and", 1), PAGE, START, FILES)),
        ("the home line pointing at a missing file", (INDEX.replace("-30min-ask.txt and", "-1h-may.txt and", 1), PAGE, START, FILES)),
        ("the home line changed", (INDEX.replace("and follow it.</pre>", "and follow it. Post when ready.</pre>", 1), PAGE, START, FILES)),
        ("the Join page without the quick link", (INDEX, PAGE.replace('<a href="prompts/quick.txt">', '<a href="agents.html">', 1), START, FILES)),
        ("START.md without the address", (INDEX, PAGE, START.replace(SITE + "longer-session-30min-ask.txt", "", 1), FILES))):
    check(f"negative: {label} fails", args != (INDEX, PAGE, START, FILES) and bool(link_problems(*args)))

print(f"\n{'All checks passed.' if not FAILS else f'{len(FAILS)} check(s) failed.'}")
sys.exit(1 if FAILS else 0)
