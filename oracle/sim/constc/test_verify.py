"""Fast checks of the certificate handoffs. No integration or simulation."""
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import py_compile
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import bound
import verify


class Handoffs(unittest.TestCase):
    def refinement(self, saving=bound.SAVING, **changes):
        # Synthetic receipt just above the strict saving threshold.
        receipt = dict(eighths=13, credits=4_776_910_002, units=10**12,
                       pi=3.141592654, meanLo=2.546479, meanHi=2.546480,
                       densityLo=0.39894227)
        receipt.update(changes)
        with patch("subprocess.check_output", return_value=json.dumps(receipt)):
            return verify.refinement("node", bound.CUBIC, bound.NOISE, saving)

    def test_combination_uses_both_savings(self):
        self.assertEqual(self.refinement(), bound.UPPER)
        with self.assertRaisesRegex(AssertionError, "combined split"):
            self.refinement(saving="0.049601")
        with self.assertRaisesRegex(AssertionError, "second split"):
            self.refinement(credits=4_776_910_000)

    def test_reject_incompatible_node_results(self):
        for change in (dict(eighths=12), dict(units=10**9), dict(credits=4_776_910_002.0)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.refinement(**change)
        for change in (dict(pi=3.14), dict(meanLo=2.54648), dict(densityLo=.399)):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                self.refinement(**change)

    def test_failed_child_cannot_supply_a_bound(self):
        with patch("subprocess.check_output", side_effect=subprocess.CalledProcessError(1, "node")):
            with self.assertRaises(subprocess.CalledProcessError):
                verify.refinement("node", bound.CUBIC, bound.NOISE, bound.SAVING)

    def test_reject_unproved_consequences(self):
        for change, message in ((dict(cost="0.15374795"), "beta"),
                                (dict(correction="0.03156"), "establish c")):
            grid = bound.GRID._replace(**change)
            with self.subTest(change=change), redirect_stdout(StringIO()):
                with self.assertRaisesRegex(AssertionError, message):
                    bound.consequences(bound.CHORD_K, bound.LOWER, bound.UPPER, grid)

    def test_assertions_required(self):
        result = subprocess.run([sys.executable, "-O", Path(verify.__file__)],
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("requires assertions", result.stderr)

    @unittest.skipUnless(shutil.which("node"), "the verifier checks for Node before imports")
    def test_same_second_edit(self):
        # Stop at the first import of the bounds. Both versions look fresh
        # to Python's normal timestamp-based bytecode cache.
        with TemporaryDirectory() as tmp:
            script = shutil.copy(verify.__file__, tmp)
            (Path(tmp)/"flint.py").write_text('__version__ = "0.9.0"')
            source = Path(tmp)/"bound.py"
            source.write_text('raise SystemExit("height 0.52712")')
            stamp = source.stat().st_mtime
            py_compile.compile(str(source), doraise=True,
                               invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP)
            source.write_text('raise SystemExit("height 0.52711")')
            os.utime(source, (stamp, stamp))
            result = subprocess.run([sys.executable, script], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stderr.strip(), "height 0.52711")


if __name__ == "__main__":
    unittest.main()
