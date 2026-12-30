#!/usr/bin/env python3
"""Check Markdown links and headings, obstruction registers, Lean names and the ledger.

Run from anywhere: python3 oracle/check_entries.py
"""
import re
import subprocess
import sys
from pathlib import Path

ORACLE = Path(__file__).resolve().parent
ROOT = ORACLE.parent
LINK = re.compile(r"\[([^\]]*)\]\(([^)\s]+)\)")
HEADING = re.compile(r"^ {0,3}(#{1,6})[ \t]+(.+?)(?:[ \t]+#+)?\s*$")
STATUSES = {"Ruled out", "Exhausted computationally", "Blocked", "Promising", "Superseded"}
MARKS = {"Lean", "Lean, conditional", "Paper", "Computer-assisted", "Simulation", "Conjecture"}
COLUMNS = ["Approach", "Aim", "Outcome", "Obstruction", "Revisit when", "Evidence"]


def files(*globs):
    """Tracked and new files, without ignored ones."""
    out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", *globs],
                         cwd=ROOT, capture_output=True, text=True, check=True)
    return [ROOT / x for x in out.stdout.splitlines() if (ROOT / x).exists()]


def declared(name, text):
    """A theorem may be declared under any suffix of its full name."""
    parts = name.split(".")
    return any(re.search(rf"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev) "
                         rf"{re.escape('.'.join(parts[i:]))}(?![\w.'])", text, re.M)
               for i in range(len(parts)))


def prose(text):
    """Skip fenced examples but keep source line numbers for diagnostics."""
    fence = ""
    for line in text.splitlines():
        if fence:
            if re.fullmatch(r" {0,3}" + fence + r"+\s*", line):
                fence = ""
        elif match := re.match(r" {0,3}(`{3,}|~{3,})", line):
            fence = match[1]
        else:
            yield line
            continue
        yield ""


def anchors(lines):
    """GitHub-style fragments for the plain ATX headings used in these notes."""
    seen = set()
    for line in lines:
        if heading := HEADING.match(line):
            title = re.sub(r"\[([^]]+)\]\([^)]+\)", r"\1", heading[2])
            base = re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-")
            name = base
            i = 0
            while name in seen:
                i += 1
                name = f"{base}-{i}"
            seen.add(name)
    return seen


def check_row(md, n, status, cells, approaches):
    if len(cells) != len(COLUMNS):
        yield f"{n}: expected {len(COLUMNS)} fields in register row"
        return
    for column, cell in zip(COLUMNS, cells):
        if cell.casefold() in {"", "-", "—", "?", "todo", "tbd"}:
            yield f"{n}: missing {column}"
    key = " ".join(cells[0].casefold().split())
    if key in approaches:
        yield f"{n}: duplicate approach {cells[0]} under {approaches[key]} and {status}"
    approaches[key] = status

    link = LINK.fullmatch(cells[-1])
    if not link or link[1] not in MARKS:
        yield f"{n}: evidence needs one link labelled with a result mark"
        return
    mark, target = link.groups()
    path = target.partition("#")[0]
    if path and (not path.endswith(".md") or ":" in path or Path(path).is_absolute()
                 or not (md.parent / path).resolve().is_relative_to(ROOT)):
        yield f"{n}: evidence must cite a local Markdown source"
    if status == "Ruled out" and mark in {"Simulation", "Conjecture"}:
        yield f"{n}: {mark} cannot justify Ruled out"
    if status == "Exhausted computationally" and mark == "Conjecture":
        yield f"{n}: a completed computation needs evidence beyond a conjecture"


def check_register(md, lines):
    """Check decisions and supporting evidence separately within one note."""
    positions = [i for i, line in enumerate(lines)
                 if (h := HEADING.match(line)) and h[1] == "##" and h[2] == "Obstruction register"]
    if not positions:
        if md == ORACLE / "notes/cart-status.md":
            yield "1: missing ## Obstruction register"
        return
    if len(positions) > 1:
        yield f"{positions[1] + 1}: duplicate obstruction register"

    groups = set()
    approaches = {}
    status = None
    rows = 0
    first = positions[0] + 1
    for n, line in enumerate(lines[first:], first + 1):
        if heading := HEADING.match(line):
            if len(heading[1]) <= 2:
                break
            if status and not rows:
                yield f"{start}: no approaches under {status}"
            status = heading[2]
            start, rows, header = n, 0, None
            if len(heading[1]) != 3 or status not in STATUSES:
                yield f"{n}: unknown research status {line}"
            if status in groups:
                yield f"{n}: duplicate status {status}"
            groups.add(status)
            continue

        if "|" not in line:
            continue
        if not status:
            yield f"{n}: table without a research status"
            continue
        line = line.strip()
        if not (line.startswith("|") and line.endswith("|")):
            yield f"{n}: register rows must begin and end with |"
            continue
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line[1:-1])]
        if header is None:
            header = n
            if cells != COLUMNS:
                yield f"{n}: expected columns {', '.join(COLUMNS)}"
            continue
        if n == header + 1:
            if len(cells) != len(COLUMNS) or not all(re.fullmatch(r":?-{3,}:?", c) for c in cells):
                yield f"{n}: invalid register table separator"
            continue
        if n != header + 2 + rows:
            yield f"{n}: expected one continuous table under {status}"
        rows += 1
        yield from check_row(md, n, status, cells, approaches)
    if not groups:
        yield f"{positions[0] + 1}: empty obstruction register"
    elif not rows:
        yield f"{start}: no approaches under {status}"


def check_markdown(md, index):
    entry = md.parent == ORACLE / "entries"
    lines = list(prose(md.read_text()))
    yield from check_register(md, lines)
    for n, line in enumerate(lines, 1):
        for label, target in LINK.findall(line):
            if re.match(r"[a-z]+:", target):
                continue
            path, sep, fragment = target.partition("#")
            if path and not re.search(r"\.\w+$|/$", path):
                continue  # mathematics that looks like a link
            file = (md.parent / path).resolve() if path else md
            if "literature/" in str(file) and file.suffix == ".pdf":
                continue  # kept locally, see AGENTS.md
            if file.suffix == ".md" and not file.is_relative_to(ROOT):
                yield f"{n}: Markdown source outside repository {target}"
            elif not file.exists() or (file.suffix == ".md" and not file.is_file()):
                yield f"{n}: no file {target}"
            elif sep and file.suffix == ".md":
                if file not in index:
                    index[file] = anchors(lines if file == md else prose(file.read_text()))
                if not fragment or fragment not in index[file]:
                    yield f"{n}: no heading for {target}"
            elif entry and file.suffix == ".lean":
                name = label.strip("`")
                if label.startswith("`") and not declared(name, file.read_text()):
                    yield f"{n}: {name} is not declared in {path}"


def main():
    index = {}
    bad = [f"{md.relative_to(ROOT)}:{error}" for md in files("*.md")
           for error in check_markdown(md, index)]
    rows = [r.split("\t") for r in (ORACLE / "ledger.tsv").read_text().splitlines()[1:]]
    listed = {r[2] for r in rows}
    gone = {r[2] for r in rows if r[1] == "deleted"}
    bad += [f"ledger: no file {f}" for f in sorted(listed - gone) if not (ROOT / f).exists()]
    bad += [f"ledger: {f} is marked deleted but exists" for f in sorted(gone) if (ROOT / f).exists()]
    notes = files("oracle/*.md", "oracle/notes/*.md", "oracle/entries/*.md")
    bad += [f"ledger: no row for {n}" for n in sorted(str(p.relative_to(ROOT)) for p in notes
            if p.parent in (ORACLE, ORACLE / "notes", ORACLE / "entries")) if n not in listed]

    print("\n".join(bad) or "ok")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
