"""Fast checks of the certificate handoffs. No integration or simulation."""
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import factorial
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


class BinTest(unittest.TestCase):
    """An independent rational interpolation check of (23) in section 3j."""

    def point(self, interval, t):
        # On [a,a+1] use x=a+t/(1+t). On [4,infinity) use x=4+t.
        d = 1 if interval == 4 else 1 + t
        x = interval + Fraction(t, d)
        b = 24 + 6*x*x + x**4
        r = x*x*(6 + x*x)/b
        p = sum(x**k/factorial(k) for k in range(1, 7))
        return x, b, r, p, d**16

    def sample(self, left, right):
        x, bx, rx, a, dx = left
        y, by, ry, b, dy = right
        w = a*b + (a+2)*(b+2)
        q = 2*a*b/w
        gap = q + q*q - 2*(y*rx + x*ry)/(x+y)
        value = gap * 720**4 * w*w * (x+y)*bx*by*dx*dy/(2*x*y)
        self.assertEqual(value.denominator, 1)
        return value.numerator

    def coefficients(self, values):
        # Newton expansion at 1,...,17. The 18th point checks the degree.
        result, basis = [0]*17, [1]
        for i in range(17):
            coefficient, remainder = divmod(values[0], factorial(i))
            self.assertEqual(remainder, 0)
            for j, c in enumerate(basis):
                result[j] += coefficient*c
            values = [y-x for x, y in zip(values, values[1:])]
            basis = [x-(i+1)*y for x, y in zip([0]+basis, basis+[0])]
        self.assertEqual(values, [0])
        return result

    def test_fifteen_rectangles(self):
        grids = [[self.point(a, t) for t in range(1, 19)] for a in range(5)]
        positive = zeros = 0
        for left, right in combinations_with_replacement(grids, 2):
            rows = [self.coefficients([self.sample(x, y) for y in right]) for x in left]
            for column in zip(*rows):
                for c in self.coefficients(column):
                    self.assertGreaterEqual(c, 0)
                    positive += c > 0
                    zeros += c == 0
        self.assertEqual((positive, zeros), (4300, 35))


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
        self.assertEqual(self.refinement(), bound.SPLIT_UPPER)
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
                                (dict(correction="0.032720"), "establish c")):
            grid = bound.GRID._replace(**change)
            with self.subTest(change=change), redirect_stdout(StringIO()):
                with self.assertRaisesRegex(AssertionError, message):
                    bound.consequences(bound.CHORD_K, bound.LOWER, bound.UPPER, grid)

    def test_averaged_grid_rounding(self):
        with redirect_stdout(StringIO()):
            bound.consequences(bound.CHORD_K, bound.LOWER, bound.UPPER, bound.AVERAGED)
            for change, message in ((dict(error="0.007316"), "beta"),
                                    (dict(correction="0.034319"), "establish c")):
                grid = bound.AVERAGED._replace(**change)
                with self.subTest(change=change), self.assertRaisesRegex(AssertionError, message):
                    bound.consequences(bound.CHORD_K, bound.LOWER, bound.UPPER, grid)

    def test_tracking_needs_both_bounds(self):
        with redirect_stdout(StringIO()):
            bound.tracking_upper(bound.UPPER, 1_735_773, 10**6)
            with self.assertRaisesRegex(AssertionError, "two-step gain"):
                bound.tracking_upper(bound.UPPER, 1_735_600, 10**6)
            with self.assertRaisesRegex(AssertionError, "kink deficit"):
                bound.tracking_upper("0.2451", 1_735_773, 10**6)

    @unittest.skipUnless(shutil.which("node"), "requires Node")
    def test_tracking_against_bit_strings(self):
        # Small asymmetric rewards and negative values exercise the
        # register ordering, boundary moves and rounding below zero.
        bits, limit, steps = [3, 2, 1], 2, 7
        rewards = [[[(19*k + x*x + 7*d*x) % 41 - 24 for x in range(8)]
                    for d in (-1, 1)] for k in range(-limit, limit+1)]
        registers = list(product(*[list(product((0, 1), repeat=n)) for n in bits]))
        states = list(product(range(-limit, limit+1), registers))
        values = {state: 0 for state in states}
        for t in range(steps):
            if t == steps-2:
                old = values
            updated = {}
            for k, reg in states:
                x = sum(r[0]*w for r, w in zip(reg, (4, 2, 1)))
                total = 0
                for triple in product((0, 1), repeat=3):
                    shifted = tuple(r[1:]+(b,) for r, b in zip(reg, triple))
                    total += max(rewards[k+limit][i][x]+values[k+d, shifted]
                                 for i, d in enumerate((-1, 1)) if abs(k+d) <= limit)
                updated[k, reg] = total//8
            values = updated
        expected = min(values[state]-old[state] for state in states)
        self.assertEqual(verify.tracking_gain("node", bits, limit, steps, rewards), expected)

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
