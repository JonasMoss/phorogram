#!/usr/bin/env python3
"""Check the entries: links resolve, cited Lean names exist, notes are in the ledger.

Run from anywhere: python3 oracle/check_entries.py
"""
import re
import subprocess
import sys
from pathlib import Path

ORACLE = Path(__file__).resolve().parent
ROOT = ORACLE.parent
LINK = re.compile(r"\[([^\]]*)\]\(([^)\s]+)\)")
bad = []


def files(*globs):
    """Tracked and new files, without ignored ones."""
    out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", *globs],
                         cwd=ROOT, capture_output=True, text=True, check=True)
    return [ROOT / x for x in out.stdout.splitlines() if (ROOT / x).exists()]


def declared(name, text):
    """A theorem may be declared under any suffix of its full name."""
    parts = name.split(".")
    return any(re.search(rf"^(?:@\[[^\]]*\]\s*)?(?:(?:public|protected|noncomputable) )*(?:theorem|lemma|def|structure|abbrev) "
                         rf"(?:_root_\.(?:\w+\.)*)?{re.escape('.'.join(parts[i:]))}(?![\w']|\.(?!\{{))", text, re.M)
               for i in range(len(parts)))


for md in files("*.md"):
    entry = md.parent == ORACLE / "entries"
    for label, target in LINK.findall(md.read_text()):
        if re.match(r"[a-z]+:", target) or target.startswith("#"):
            continue
        path = target.split("#")[0]
        if not re.search(r"\.\w+$|/$", path):
            continue  # mathematics that looks like a link
        file = (md.parent / path).resolve()
        if "literature/" in str(file) and file.suffix == ".pdf":
            continue  # kept locally, see AGENTS.md
        if not file.exists():
            bad.append(f"{md.relative_to(ROOT)}: no file {target}")
        elif entry and file.suffix == ".lean":
            name = label.strip("`")
            if label.startswith("`") and not declared(name, file.read_text()):
                bad.append(f"{md.relative_to(ROOT)}: {name} is not declared in {path}")

rows = [r.split("\t") for r in (ORACLE / "ledger.tsv").read_text().splitlines()[1:]]
listed = {r[2] for r in rows}
gone = {r[2] for r in rows if r[1] == "deleted"}
bad += [f"ledger: no file {f}" for f in sorted(listed - gone) if not (ROOT / f).exists()]
bad += [f"ledger: {f} is marked deleted but exists" for f in sorted(gone) if (ROOT / f).exists()]
notes = files("oracle/*.md", "oracle/notes/*.md", "oracle/entries/*.md")
bad += [f"ledger: no row for {n}" for n in sorted(str(p.relative_to(ROOT)) for p in notes
        if p.parent in (ORACLE, ORACLE / "notes", ORACLE / "entries")) if n not in listed]

print("\n".join(bad) or "ok")
sys.exit(bool(bad))
