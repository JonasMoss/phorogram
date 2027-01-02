"""Small independent checks. Run from this directory with python -m unittest."""
import unittest

import numpy as np
from numpy.testing import assert_allclose, assert_array_equal

import estimator as e


def partitions(g, minimum):
    for mask in range(1 << (g-1)):
        path = np.array([0]+[i for i in range(1, g) if mask & (1 << (i-1))]+[g])
        if np.min(np.diff(path)) >= minimum:
            yield path


def cost(path, m, q, price):
    p = np.diff(m[path])
    return ((len(m)-1)*(p/np.diff(path))@(p-2*np.diff(q[path]))
            + price*np.count_nonzero(np.diff(path, 2)))


class Search(unittest.TestCase):
    def test_exhaustive(self):
        rng = np.random.default_rng(746)
        for g in range(1, 11):
            for minimum in range(1, g+1):
                options = list(partitions(g, minimum))
                for price in (0., .003, .2, 100.):
                    x = np.round(rng.random(13)*g)/g
                    m = e._empirical(x, np.arange(g+1)/g)/len(x)
                    q = np.r_[0., rng.normal(1/g, .15, g).cumsum()]
                    opt = min(cost(z, m, q, price) for z in options)
                    for path in e._numpy_path, e._path:
                        z = path(m, q, price, minimum)
                        self.assertTrue(np.all(np.diff(z) >= minimum))
                        self.assertEqual((z[0], z[-1]), (0, g))
                        self.assertAlmostEqual(cost(z, m, q, price), opt, places=11)

    def test_recount(self):
        for a, b in [(0., 1.), (-3., 7.25)]:
            for g in [1, 7, 31, 128]:
                grid = a+(b-a)*(np.arange(g+1)/g)
                x = np.r_[grid, grid[::3], a, a, b, b, b]
                f = e.fit(x, cells=g, support=(a, b))
                assert_array_equal(f.counts, np.histogram(x, f.edges)[0])
                assert_allclose(f.density(f.edges), np.r_[f.heights, f.heights[-1]])
                assert_allclose(f.density([a-1, b+1, np.nan]), [0., 0., np.nan])
                assert_allclose(np.diff(f.edges)@f.heights, 1.)

    def test_affine_and_price(self):
        x = np.random.default_rng(987).beta(2, 8, 500)
        f = e.fit(x)
        y = e.fit(2*x-4, support=(-4, -2))
        assert_allclose(f.edges*2-4, y.edges)
        assert_allclose(f.heights/2, y.heights)
        assert_array_equal(f.indices, e.fit(x[::-1]).indices)
        assert_array_equal(f.run_starts, np.r_[0, np.nonzero(np.diff(f.indices, 2))[0]+1])
        runs = [e.fit(x, penalty=p, min_cells=3).runs for p in (0, .1, .3, 1., 1e6)]
        self.assertTrue(np.all(np.diff(runs) <= 0))
        self.assertEqual(runs[-1], 1)
        for z in ([0., 1.], [1.]*10, [.25]*8):
            self.assertEqual(sum(e.fit(z).counts), len(z))

    def test_invalid(self):
        for x in ([], [1.], [0., np.inf], [-1, 1], [0, np.nan], [[0., 1.]]):
            with self.assertRaises(ValueError):
                e.fit(x)
        for kwargs in (dict(support=(1, 1)), dict(cells=1.5), dict(min_cells=0),
                       dict(penalty=-1), dict(penalty=np.inf), dict(cells=4097)):
            with self.assertRaises(ValueError):
                e.fit([0, 1], **kwargs)


class Pilot(unittest.TestCase):
    def test_spline_loo(self):
        x = np.array([0., .125, .5, .6, .7, .8, .84, 1.])
        for k, (score, q) in enumerate(e._splines(x, np.arange(33)/32, 8), 1):
            hats = np.maximum(0., 1-np.abs(k*x[:, None]-np.arange(k+1)))
            gram = np.linalg.inv(e._gram(k)[0])
            y = np.linalg.solve(gram, hats.mean(axis=0))
            loo = [row@np.linalg.solve(gram, np.delete(hats, i, 0).mean(axis=0))
                   for i, row in enumerate(hats)]
            self.assertAlmostEqual(score, 1+y@gram@y-2*np.mean(loo))
            t = np.arange(33)/32
            z = np.maximum(0., t[:, None]-np.arange(k)/k)
            jump = np.diff(np.r_[0., np.diff(y)*k])
            assert_allclose(q, y[0]*t+.5*(z*z)@jump, atol=2e-14)

    def test_legendre_loo(self):
        from scipy.special import eval_legendre
        x = np.array([0., .08, .125, .45, .81, 1.])
        t = np.arange(19)/18
        scores, primitives = e._legendre(x, t, 10)
        nodes, weights = np.polynomial.legendre.leggauss(10)
        for k, score, prim in zip([1, 2, 4, 8], scores, primitives):
            j = np.arange(1, k+1)

            def basis(z):
                return np.sqrt(2*j+1)*eval_legendre(j, 2*z[..., None]-1)

            phi = basis(x)
            a = phi.mean(axis=0)
            loo = [row@np.delete(phi, i, 0).mean(axis=0) for i, row in enumerate(phi)]
            self.assertAlmostEqual(score, a@a-2*np.mean(loo))
            y = 1+basis(t[:, None]*(nodes+1)/2)@a
            assert_allclose(prim, .5*t*(y@weights), atol=1e-13)
        big = np.tile(x, 1500)
        _, pb = e._legendre(big, t, 10)
        assert_allclose(pb, primitives, atol=1e-13)
        h = e.fit(big, cells=60, legendre=True)
        assert_array_equal(h.counts, np.histogram(big, h.edges)[0])

    def test_gaussian_loo(self):
        x = np.array([0., .125, .5, .8, 1.])
        g = 13
        s, p = e._gaussians(x, g, 8)
        mid = (np.minimum(np.floor(4096*x), 4095)+.5)/4096
        j = np.pi*np.arange(1, 33)
        phi = np.sqrt(2)*np.cos(mid[:, None]*j)
        assert_allclose(p[0], 1/g)
        for i, scale in enumerate(2**np.arange(-1., 3.01, .25), 1):
            h = np.exp(-.5*(j/np.pi/scale)**2)
            coef = h*phi.mean(axis=0)
            loo = [row@(h*np.delete(phi, k, 0).mean(axis=0)) for k, row in enumerate(phi)]
            self.assertAlmostEqual(s[i], coef@coef-2*np.mean(loo))
            t = np.arange(g+1)/g
            q = t+np.sqrt(2)*np.sin(t[:, None]*j)@(coef/j)
            assert_allclose(p[i], np.diff(q), atol=2e-14)


if __name__ == '__main__':
    unittest.main()
