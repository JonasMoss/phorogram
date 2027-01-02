"""Checks of units.py. By an AI agent. No human has read this.     python3 test_units.py [name of a test ...]"""
import sys, time
import numpy as np
import units as u
import bench
from parts import Density, INF
from tags import Table
NS = u.NS


def setup(m, M=600): t = Table(m); x = u.mesh(m, t, M); return t, t.I(t.f**2), x, u.Cells(m, x), (m.lo == -INF, m.hi == INF)
def say(name, err, tol): print(f'{"ok" if err <= tol else "FAILS":6}{name:78} {err:.1e} (allowed {tol:.0e})'); assert err <= tol, name


def test_bins():
    "degree 0 of the dynamic programming against the frozen V_n"
    for i in ('wave-t4', 'tent', 'pole-end-0.25', 'bump-F30', 'tails-R-lighter', 'like-claims'):
        m = bench.density(i); t, f2, x, c, free = setup(m, 1500); T, Z = u.costs(c, np.arange(len(x)), 0); V = np.array([f2 + u.path(T, Z, 1 / n, free, 1 / n)[0] for n in NS[:7]]); say(f'degree 0 against version 1, {i}', np.abs(V / bench.curve(i, 'V')[:7] - 1).max(), 1e-2)


def test_pairs():
    "the fast sums over pairs against Gauss nodes, for one piece"
    for i, d in (('wave-t4', 3), ('pole-end-0.45', 1), ('tails-R-lighter', 3)):
        m = bench.density(i); t, f2, x, c, free = setup(m); T, Z = u.costs(c, np.arange(len(x)), d); e = 0.; rng = np.random.default_rng(1)
        for a, b in np.sort(rng.integers(0, len(x), (40, 2)), 1):
            if a == b: continue
            w = x[b] - x[a]; y = (c.X[a:b].ravel() - x[a]) / w; f = c.fw[a:b].ravel(); P = [np.polynomial.polynomial.polyval(y, p) / np.sqrt(w) for p in u.PHI[:d + 1]]; e = max(e, abs(T[a, b - a - 1] / sum((p @ f)**2 for p in P) - 1), abs(Z[a, b - a - 1] / sum(p**2 @ f for p in P) - 1))
        say(f'sums of one piece, {i}, degree {d}', e, 1e-9)


def test_splines():
    "the loss of a spline against a QR decomposition on the nodes"
    from scipy.interpolate import BSpline
    for i, d in (('bump-F30', 3), ('pole-one-0.35', 1), ('unb-peak-F8', 3)):
        m = bench.density(i); t, f2, x, c, free = setup(m); P, e = u.separate(m, c, d, f2, free); U, K = u.spline(m, c, d, f2, free, P, e); x3 = u.clean(np.concatenate([x] + [q[0] for q in K if q])); c = u.Cells(m, x3); err = 0.
        assert (U <= P * (1 + 1e-12)).all()
        for j, q in enumerate(K):
            if not q: continue
            e, cuts, o = np.array(q[0]), q[1], q[2]; X, f = c.X.ravel(), c.fw.ravel(); s = np.r_[[e[0]] * d, np.sort(np.r_[e, np.repeat([y for y in cuts if e[0] < y < e[-1]], d)]), [e[-1]] * d]; top = np.nextafter(e[-1], -INF); w = np.diff(e)[:, None]; k = slice(d * o[0], len(s) - d - 1 - d * o[1])
            B = BSpline.design_matrix(np.clip((e[:-1, None] + w * u.X8).ravel(), e[0], top), s, d).toarray()[:, k] * np.sqrt((w * u.W8).ravel())[:, None]; g = np.linalg.norm(B, axis=0); R = np.linalg.qr(B / g, mode='r'); I = (X >= e[0]) & (X <= e[-1])
            A = np.linalg.solve(R.T, (BSpline.design_matrix(np.clip(X[I], e[0], top), s, d).toarray()[:, k] / g).T); b = (A @ f[I]) @ (A @ f[I]); err = max(err, abs((f2 - b + ((A**2 @ f[I]).sum() - b) / NS[j]) / U[j] - 1))
        say(f'loss of the best spline against QR, {i}, degree {d}', err, 1e-7)


def test_limits():
    "P and U against their limits for 1 - cos(2 pi x)/2"
    m = Density('I', [1., 'wave', dict(k=1, a=.5)]); t, f2, x, c, free = setup(m); y = (np.arange(200000) + .5) / 200000
    for d, CP, CU in ((1, .7703, .4424), (3, .7310, .2990)):
        s = d + 1; J = np.mean((1 - .5 * np.cos(2 * np.pi * y))**(2 * s / (2 * s + 1)) * (.5 * (2 * np.pi)**s * np.abs(np.cos(2 * np.pi * y + s * np.pi / 2)))**(2 / (2 * s + 1))); L = J * NS**(-2 * s / (2 * s + 1))
        P, e = u.separate(m, c, d, f2, free); U, _ = u.spline(m, c, d, f2, free, P, e); print(f'      degree {d}: P and U over their limits at n = 1e4, 1e5, 1e6:', (P / CP / L)[4::2].round(3), (U / CU / L)[4::2].round(3)); say(f'U over its limit at 1e6, degree {d}', abs(U[-1] / CU / L[-1] - 1), .25)


def test_equal():
    "equal knots against the same splines by the other code, and on R against a wide interval"
    for i, d, k in (('pole-one-0.35', 1, 37), ('wave-t4', 3, 9), ('wave-t4', 1, 300), ('bump-F30', 3, 1), ('pole-end-0.45', 3, 211)):
        m = bench.density(i); t, f2, x, c, free = setup(m); e = np.linspace(0, 1, k + 1); S = u.Splines(u.Cells(m, u.clean(np.r_[x, e])), d, f2); say(f'equal knots, {i}, degree {d}, {k} cells', np.abs(u.equal(m, x, d, f2, 0., 1., 1 / k, 0.) / S.loss(tuple(S.snap(e)), ()) - 1).max(), 1e-8)
    for dom, kind, a, b in (('R', 'normal', -9., 9.), ('H', 'gamma', 0., 40.)):
        m = Density(dom, [1., kind, {} if dom == 'R' else dict(a=3.)]); t, f2, x, c, free = setup(m); d = 3; h = .7; e = (a - (d + .3) * h if dom == 'R' else 0.) + h * np.arange(int(np.ceil((b - a) / h)) + 2 * d + 3); y = u.clean(np.r_[x[(x > e[0]) & (x < e[-1])], e]); S = u.Splines(u.Cells(m, y), d, f2)
        say(f'equal knots, {kind} on {dom}', np.abs(u.equal(m, x, d, f2, a, b, h, .3) / S.loss(tuple(S.snap(e)), (), (dom == 'R', True)) - 1).max(), 1e-7)


def test_kernel():
    "one bandwidth against the closed form for the normal density, and against quadrature on [0,inf)"
    m = Density('R', [1., 'normal', {}]); t, f2, *_ = setup(m); h = np.geomspace(.01, 3, 4000)[:, None]; L = ((1 / (NS * h) + (1 - 1 / NS) / np.sqrt(1 + h * h) - 2**1.5 / np.sqrt(2 + h * h) + 1) / (2 * np.sqrt(np.pi))).min(0); say('normal density against the closed form', np.abs(u.one_bandwidth(m, t, f2, 1e-4) / L - 1).max(), 2e-3)
    from scipy.special import erfcx, erfc
    m = Density('H', [1., 'gamma', dict(a=1.)]); t, f2, *_ = setup(m); best = {False: np.full(len(NS), INF), True: np.full(len(NS), INF)}
    gx, gw = np.polynomial.legendre.leggauss(12)
    for h in np.geomspace(.0015, 1.5, 200):
        e = np.r_[np.linspace(-9 * h, 9 * h, 200), np.geomspace(9 * h + .01, 45, 200)]; y = (e[:-1, None] + np.diff(e)[:, None] * (gx + 1) / 2).ravel(); w = (np.diff(e)[:, None] * gw / 2).ravel(); g = lambda x, r=1.: .5 * np.exp(-r * x + r * r * h * h / 2) * erfc((r * h - x / h) / np.sqrt(2))          # E K_h(x - X)
        f = np.where(y > 0, np.exp(-np.maximum(y, 0)), 0.); q = y > 0; h2 = h / np.sqrt(2); k2 = lambda x: .5 * np.exp(-x + h2 * h2 / 2) * erfc((h2 - x / h2) / np.sqrt(2)) / (2 * np.sqrt(np.pi) * h)          # E K_h(x - X)^2
        E = g(y); best[True] = np.minimum(best[True], w @ (E - f)**2 + (w @ k2(y) - w @ E**2) / NS); E = (g(y) + g(-y))[q]; cross = np.exp(-y[q]**2 / h**2) / (np.pi * h * h) * h * np.sqrt(np.pi) / 2 * erfcx(h / 2)
        best[False] = np.minimum(best[False], w[q] @ (E - f[q])**2 + (w[q] @ (k2(y) + k2(-y))[q] + w[q] @ cross - w[q] @ E**2) / NS)
    for o in (False, True): say(f'exponential density, {"no " if o else ""}reflection, against quadrature', np.abs(u.one_bandwidth(m, t, f2, 1e-4, o) / best[o] - 1)[:7].max(), 1e-2)


if __name__ == '__main__':
    t0 = time.time(); T = sys.argv[1:] or [k[5:] for k in globals() if k.startswith('test_')]
    for k in T: globals()['test_' + k]()
    print(f'{time.time() - t0:.0f} s, all checks passed')
