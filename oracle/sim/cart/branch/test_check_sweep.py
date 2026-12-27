"""Integer checker regressions, using no experimental data."""

import math
from pathlib import Path
from random import Random
import tempfile
import unittest

import check_sweep as check


class CheckSweep(unittest.TestCase):
    def test_integer_bounds_and_decisions(self):
        rng = Random(129)
        for n in (64, 256, 1024):
            columns = [[rng.randrange(80001) for _ in range(n)] for _ in range(12)]
            columns += [columns[0], [30810]*n, [30809]*n, [30811]*n]
            den = check.DENOM**n
            products = []
            for col in columns:
                num = math.prod(check.DENOM + 3*(s-30810) for s in col)
                products.append(num)
                lo, hi = check.product_bounds(col)
                self.assertLessEqual(lo*den, check.UNIT*num)
                self.assertLessEqual(check.UNIT*num, hi*den)
            for threshold in (1, 10000, 20000):
                expected = (sum(p >= threshold*den for p in products),
                            products.index(min(products)), min(products)//den)
                self.assertEqual(check.decide(columns, threshold), expected)

    def test_ties_and_one_failed_column(self):
        self.assertEqual(check.decide([[30810]*64]*3, 1), (3, 0, 1))
        high = [80000]*128
        self.assertEqual(check.decide([high, [0]*128, high], 20000), (2, 1, 0))
        # An exact product strictly below one although its interval
        # includes one. Use two independent block rounding steps.
        from unittest.mock import patch
        with patch.object(check, "UNIT", 1):
            self.assertEqual(check.decide([[30809]*128, [30810]*128], 1), (1, 0, 0))

    def test_records(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"row.csv"
            for counts, value in [("10,1,7,1,4,0,0", 0), ("10,1,7,1,4,0,1", 0)]:
                path.write_text(counts + (f",{value}"*3968) + "\n")
                self.assertEqual(len(list(check.read(path, 3968, 250000))), 1)
            with self.assertRaises(ValueError):
                check.check([path], tail=True)
            for counts, value in [("10,1,0,0,0,0,1", 1), ("10,1,0,0,0,0,0", 80001),
                                  ("10,1,0,0,0,1,0", 0), ("250001,1,0,0,0,0,0", 1)]:
                path.write_text(counts + (f",{value}"*3968) + "\n")
                with self.assertRaises(ValueError):
                    list(check.read(path, 3968, 250000))


if __name__ == "__main__":
    unittest.main()
