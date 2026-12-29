"""Small synthetic checks independent of any stored simulation rows."""
import contextlib
import gzip
import io
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import numpy as np

import bracket
import precision


class PrecisionTest(unittest.TestCase):
    design = (2, 42, 64, 32, 16, 0, 1)

    def data(self):
        rows = []
        for seed in (42, 43):
            for t in (32,64):
                for r in (16,32):
                    x = .2+(r==32)*.001
                    rows.append([seed, t, 32, r, (t*x-2)/(t-10), .28, .13, .14, x, 0])
        return rows

    def encode(self, rows):
        return (precision.HEADER+'\n'+'\n'.join(','.join(map(str, v)) for v in rows)).encode()

    def test_coupling(self):
        x = precision.checked(self.encode(self.data()), self.design)
        term = precision.contributions([x[:,:,:1],x])[1]
        self.assertAlmostEqual(term[0,2], .001*(64/54-32/22))
        for row, col, value in [(0,0,43),(0,5,.27),(3,4,.21),(3,6,9),(1,8,.5),
                                (0,9,.1),(4,5,np.nan)]:
            rows = self.data()
            rows[row][col] = value
            with self.assertRaises(ValueError):
                precision.checked(self.encode(rows), self.design)

    def test_packed(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/'example.csv.gz'
            rows = self.data()
            path.write_bytes(gzip.compress(self.encode(rows)))
            self.assertEqual(precision.load(path,[self.design])[0].shape,(2,2,2,10))
            for bad in (rows[1:],rows+rows[:1]):
                path.write_bytes(gzip.compress(self.encode(bad)))
                with self.assertRaises(ValueError):
                    precision.load(path,[self.design])

    def test_shared_error(self):
        base = np.zeros((2,4))
        delta = np.array([[1,0,1,1],[3,0,3,3]])
        mean, var = precision.combine([base,delta], .25,.125,1)
        np.testing.assert_allclose(mean,[4.25,.25,4,4])
        np.testing.assert_allclose(var,[4.125,.125,4,4])

    def test_joint_prediction(self):
        prior = np.array([1.,3.])
        future = [np.array([1.,3.]),np.array([.5,2.5])]
        mean, q = precision.prediction(future, prior, 1)
        np.testing.assert_allclose(mean,[1,.5])
        # Two unit residuals, covariance I + w w', w=(1/2,1/4).
        self.assertAlmostEqual(q,2-.75**2/(1+.5**2+.25**2))

    def test_support(self):
        bracket.check_design()
        with patch.object(bracket,'RATE',7000), self.assertRaises(ValueError):
            bracket.check_design()

    def test_interval_signs(self):
        blocks = []
        for n,_,_,r,c,_,_ in bracket.RUNS:
            block = np.zeros((n,1,1+(c!=r),10))
            block[...,8:10] = [.219,.217]
            blocks.append(block)
        with contextlib.redirect_stdout(io.StringIO()):
            actual = bracket.analyze(blocks)
        q = math.log(40)/bracket.RATE
        expected = bracket.continuum(.217-q, .219+q, 1024)
        np.testing.assert_allclose(actual,expected)
        self.assertLess(actual[0], .217)
        self.assertGreater(actual[1], .219)
        self.assertEqual(bracket.continuum(-.01, .3, 1024), (0.,math.inf))


if __name__ == '__main__':
    unittest.main()
