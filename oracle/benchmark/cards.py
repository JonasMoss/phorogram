"""The numbers on the cards of `hidden` and `equal-choice` that build.py does not give. All are exact mean losses with f known, or first order for the likelihood.

    python3 cards.py hidden | equal-choice | waves
"""
import importlib, os, sys
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import xlogy
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, 'series')]
import curves as C
from tags import Table, tags


def loss(p, h, n, f2): return f2 + (p / (n * h) - (1 + 1 / n) * p * p / h).sum()


def missed(d, base, n):
    "loss under d of the best partition for `base`"
    x = C.grid(base, Table(base), 3000); F = base.cdf(x); A = 1 + 1 / n; D = np.zeros(len(x)); P = np.zeros(len(x), int)
    for j in range(1, len(x)):
        p = F[j] - F[:j]; q = D[:j] + p * (1 / n - A * p) / (x[j] - x[:j]); P[j] = q.argmin(); D[j] = q[P[j]]
    e = [len(x) - 1]
    while e[-1]: e.append(P[e[-1]])
    e = x[e[::-1]]; return loss(np.diff(d.cdf(e)), np.diff(e), n, tags(d)['f2'])


def pilot(d, n):
    "the least mean squared error of the least squares linear spline on q = 2^j cells with q^3 <= n, and that q"
    g, w = leggauss(16); ed = np.linspace(0, 1, 513); h = np.diff(ed)[:, None]; x = (ed[:-1, None] + h * (1 + g) / 2).ravel(); W = (h * w / 2).ravel(); f = d.pdf(x); out = []
    for q in 2**np.arange(0, 12):
        if q**3 > n: break
        B = np.maximum(0, 1 - np.abs(x * q - np.arange(q + 1)[:, None])); G = (B * W) @ B.T; c = (B * W) @ f; a = np.linalg.solve(G, c); S = (B * W * f) @ B.T
        out.append((W @ f**2 - c @ a + (np.trace(np.linalg.solve(G, S)) - c @ a) / n, int(q)))
    return min(out)


def aic(d, n):
    "squared error of a typical number of equal bins near the one that is best in the mean for the likelihood, over the least squared error"
    t = tags(d); k0 = (n * t['R'] / 6)**(1 / 3); R = []
    for r in np.geomspace(.3, 2.2, 50):
        L, K = [], []
        for k in range(int(k0 * r / 1.05), int(k0 * r * 1.05) + 1): p = np.diff(d.cdf(np.arange(k + 1) / k)); L.append(loss(p, 1 / k, n, t['f2'])); K.append(-xlogy(p, p * k).sum() + (k - 1) / (2 * n))
        R.append((np.mean(L), np.mean(K)))
    R = np.array(R); return R[R[:, 1].argmin(), 0] / R[:, 0].min()


if __name__ == '__main__':
    what = sys.argv[1]; S = importlib.import_module(what.replace('-', '_'))
    for r in S.rows():
        d = r['density']
        if what == 'hidden':
            d = d or S.LINE; v = C.study(d, tree=False)['V'][6]; e, q = pilot(d, 1e5); print(f"{r['id']:12} missed {missed(d, S.LINE, 1e5) / v:.2f}   pilot {e / v:.2f} with {q} cells", flush=True)
        elif what == 'waves':
            if d.domain != 'I': continue
            v = C.study(d, tree=False)['V']; one = tags(d)['f2'] - 1; o = []
            for n, i in ((1e4, 4), (1e5, 6)): e, q = pilot(d, n); o.append(f'n={n:g}: one bin {one / v[i]:5.1f}   pilot {e / v[i]:5.2f} with {q:2} cells')
            print(f"{r['id']:16}", '   '.join(o), flush=True)
        elif d is not None and r['id'][:5] in ('spike', 'exp-r', 'cusp-', 'trian', 'zero-'):
            t = tags(d); print(f"{r['id']:12} rho {t['rho'] or 0:.2f} predicted {(2 * t['rho'] + t['rho']**-2) / 3 if t['rho'] and t['rho'] < 1e9 else 0:.3f}   computed {aic(d, 1e5):.3f}", flush=True)
