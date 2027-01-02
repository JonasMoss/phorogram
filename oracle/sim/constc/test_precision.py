"""Synthetic checks and independent replays of both fixed-design studies."""
import contextlib
import csv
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


def product_check(path, design):
    """Read the original decimal strings and multiply factors without log1p."""
    from decimal import Decimal as D, localcontext

    with localcontext() as ctx, gzip.open(path, 'rt') as f:
        ctx.prec = 50
        cap, rate = D('.625'), D(6450)
        centers = (D('.217'), D('.219'))
        products = [D(1), D(1)]
        rows = csv.DictReader(f)
        for n, first, _, r, coarse, _, _ in design:
            for seed in range(first, first+n):
                change = [D(0), D(0)]
                for res in sorted({r, coarse}):
                    row = next(rows)
                    if (int(row['seed']), int(row['r'])) != (seed,res):
                        raise ValueError('pairing error')
                    for j, field in enumerate(('free','pinned')):
                        value = min(D(row[field]), cap**2)
                        change[j] += value if res == r else -value
                for j, sign in enumerate((1,-1)):
                    x = change[j] - (centers[j] if r == coarse else 0)
                    products[j] *= 1 + sign*rate*x/n
        if next(rows, None) is not None:
            raise ValueError('unexpected rows')
        lower = centers[0] + (products[0]/40).ln()/rate
        upper = centers[1] - (products[1]/40).ln()/rate
        step = 1/D(design[-1][3])
        excess = cap-D('.49')
        q = (-512*excess**2).exp()/(1024*excess)
        if upper.sqrt()+step >= D('.49')-q:
            raise ValueError('unclipping criterion failed')
        return float((lower.sqrt()-step)**2), float((upper.sqrt()+step)**2+2*cap*q)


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


    def test_stored_point_estimate(self):
        blocks = precision.load(precision.HERE/'precision.csv.gz')
        # Recompute the linear estimate directly from columns at full T.
        phi, phi_var = precision.ranges.anchor()
        pieces = [blocks[0][:,-1,0,4]-blocks[0][:,-1,0,5]]
        pieces.extend(b[:,-1,1,4]-b[:,-1,0,4] for b in blocks[1:])
        pieces[-1] *= 2
        direct = phi + sum(x.mean() for x in pieces)
        se = math.sqrt(phi_var + sum(x.var(ddof=1)/len(x) for x in pieces))
        m, v = precision.combine(precision.contributions(blocks), phi, phi_var, 1)
        np.testing.assert_allclose([direct,se], [m[0],math.sqrt(v[0])], atol=1e-14, rtol=0)
        self.assertAlmostEqual(direct, .2199284, places=7)
        self.assertAlmostEqual(se, .0000706, places=7)

    def test_stored_confidence_limits(self):
        path = precision.HERE/'bracket.csv.gz'
        blocks = precision.load(path, bracket.RUNS)
        prefix = precision.load(precision.HERE/'prefix.csv.gz', bracket.PREFIX)
        with contextlib.redirect_stdout(io.StringIO()):
            bounds = bracket.analyze(blocks)
            bracket.diagnostics(blocks, prefix)
        self.assertEqual(math.floor(bounds[0]*100000), 21743)
        self.assertEqual(math.ceil(bounds[1]*100000), 22216)
        np.testing.assert_allclose(bounds, product_check(path, bracket.RUNS),
                                   rtol=0, atol=1e-14)


if __name__ == '__main__':
    unittest.main()
