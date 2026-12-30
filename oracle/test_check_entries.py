"""Run from the repository root with python3 -B -m unittest oracle.test_check_entries."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from oracle import check_entries as check

REGISTER = """## Obstruction register

### Blocked

| Approach | Aim | Outcome | Obstruction | Revisit when | Evidence |
|---|---|---|---|---|---|
| Two lines | Bound cost | Below 3 | Lost mass | Better prices | [Paper](proof.md#1-a-bound) |
"""


class TestEntries(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        paths = patch.multiple(check, ROOT=root, ORACLE=root / "oracle")
        paths.start()
        self.addCleanup(paths.stop)
        self.note = check.ORACLE / "notes/cart-status.md"
        self.note.parent.mkdir(parents=True)
        self.note.with_name("proof.md").write_text(
            "## 1. A bound?\n## 1. A bound?\n~~~\n### Hidden\n~~~\n")

    def errors(self, source):
        self.note.write_text(source)
        return "\n".join(check.check_markdown(self.note, {}))

    def test_valid_groups_and_escaped_pipe(self):
        for status in check.STATUSES:
            with self.subTest(status=status):
                trial = REGISTER.replace("Blocked", status).replace("cost", r"x\|y")
                self.assertEqual(self.errors(trial), "")

    def test_missing_or_empty_register(self):
        self.assertIn("missing ##", self.errors("# CART"))
        self.assertIn("empty obstruction register", self.errors("## Obstruction register"))
        self.assertIn("no approaches", self.errors(REGISTER + "\n### Promising\n"))

    def test_invalid_groups(self):
        self.assertIn("unknown research status", self.errors(REGISTER.replace("Blocked", "Done")))
        self.assertIn("without a research status", self.errors(REGISTER.replace("### Blocked", "")))
        self.assertIn("duplicate obstruction register", self.errors(REGISTER * 2))
        self.assertIn("duplicate status", self.errors(REGISTER + "\n### Blocked\n"))

    def test_duplicate_approach_across_decisions(self):
        second = REGISTER.split("\n", 1)[1].replace("Blocked", "Promising")
        errors = self.errors(REGISTER + second.replace("Two lines", "Two   LINES"))
        self.assertIn("duplicate approach", errors)
        self.assertIn("Blocked and Promising", errors)

    def test_missing_fields_and_bad_tables(self):
        for field, replacement, expected in [
            ("Better prices", " ", "missing Revisit when"),
            ("Lost mass", "TBD", "missing Obstruction"),
            ("Below 3 |", "", "expected 6 fields"),
            ("Outcome", "Result", "expected columns"),
            ("|---|", "|?|", "invalid register table separator"),
            ("| Two lines", "Two lines", "begin and end"),
            ("| Two lines", "\n| Two lines", "continuous table"),
        ]:
            with self.subTest(field=field):
                self.assertIn(expected, self.errors(REGISTER.replace(field, replacement)))

    def test_evidence(self):
        self.assertIn("result mark", self.errors(REGISTER.replace("Paper", "Proof")))
        for target in ("https://example.org/p.md", "proof.txt", "../../../p.md"):
            with self.subTest(target=target):
                self.assertIn("local Markdown", self.errors(REGISTER.replace("proof.md", target)))
        for mark in ("Simulation", "Conjecture"):
            trial = REGISTER.replace("Blocked", "Ruled out").replace("Paper", mark)
            self.assertIn("cannot justify Ruled out", self.errors(trial))
        trial = REGISTER.replace("Blocked", "Exhausted computationally").replace("Paper", "Conjecture")
        self.assertIn("completed computation", self.errors(trial))

    def test_bad_file_and_fragment_report_line(self):
        self.assertIn("7: no file", self.errors(REGISTER.replace("proof.md", "gone.md")))
        self.assertIn("7: no heading", self.errors(REGISTER.replace("1-a-bound", "hidden")))
        self.assertIn("7: no heading", self.errors(REGISTER.replace("proof.md", "")))

    def test_same_file_duplicate_headings_and_fences(self):
        example = "```md\n" + REGISTER + "```\n"
        extra = "\n## Other\n[Local](#other) [Second](proof.md#1-a-bound-1)\n| data | only |\n"
        self.assertEqual(self.errors(example + REGISTER + extra), "")
        self.assertIn("no heading", self.errors(REGISTER + extra.replace("#other", "#gone")))

    def test_lean_declarations_still_checked_in_entries(self):
        self.note = check.ORACLE / "entries/test.md"
        self.note.parent.mkdir()
        self.note.with_name("Test.lean").write_text("theorem found : True := trivial\n")
        self.assertEqual(self.errors("[`Test.found`](Test.lean)"), "")
        self.assertIn("not declared", self.errors("[`Test.gone`](Test.lean)"))
