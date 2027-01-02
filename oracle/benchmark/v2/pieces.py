"""Prototype for version 2: units for smooth estimators, for densities on [0,1]. By an AI agent. No human has read this.

    python3 pieces.py limits                 # separate pieces and splines of degrees 0, 1 and 3 against their limits C_s J_s n^(-2s/(2s+1)), s = degree + 1
    python3 pieces.py run PART OF OUT        # all densities of version 1 on [0,1] with index PART modulo OF. With OF = 8 a part takes about a minute
    python3 pieces.py table OUT ...          # the numbers in README.md
    python3 pieces.py logpoles               # the rate of one bandwidth at a logarithmic pole

V^(d): least mean loss of separate pieces of degree d on a partition fixed before the data. With orthonormal functions p_j and t_j = int p_j f, the projection of the sample on their span has the mean
loss int f^2 - sum t_j^2 + (sum int p_j^2 f - sum t_j^2)/n. Dynamic programming over 500 edges. At n = 1e6 that is up to 15 percent too high for a few densities with many waves, and mostly below 1.
U^(d): least mean loss of splines of degree d, where each knot is smooth (d-1 derivatives are continuous) or a full cut. The knots are searched, not optimised: the best partitions for separate pieces at
34 prices per number, with no cuts, with knots moved onto the rough points and cut there, or with cuts everywhere (this is V^(d)). So U^(d) is the exact mean loss of some spline, and an upper bound of the least one.
K: least mean loss of the Gaussian kernel with reflection at 0 and 1 and one bandwidth, exactly, in cosines."""
import json, os, sys
import numpy as np
from scipy.interpolate import BSpline
from numpy.polynomial import Polynomial, legendre
from scipy.fft import dct
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import bench
from curves import grid
from tags import Table
NS = 10.**np.arange(2, 7); DEG = 3
X8, W8 = legendre.leggauss(8); X8, W8 = (X8 + 1) / 2, W8 / 2
PHI = [np.pad(np.sqrt(2 * j + 1) * Polynomial(legendre.leg2poly([0] * j + [1]))(Polynomial([-1, 2])).coef, (0, DEG - j)) for j in range(DEG + 1)]
SQ = [np.convolve(p, p) for p in PHI]


def cells(m, x):
    "nodes, and weights times f, in each cell. In cells at a special point the nodes crowd there, and the mass is set right"
    a, b = x[:-1], x[1:]; w = b - a; sp = np.array(m.special()); q = 12; L = np.isin(a, sp); R = np.isin(b, sp) & ~L
    X = a[:, None] + w[:, None] * X8; W = np.tile(W8, (len(a), 1)); W[L | R] = q * X8**(q - 1) * W8
    X[L] = a[L][:, None] + w[L][:, None] * X8**q; X[R] = b[R][:, None] - w[R][:, None] * X8**q
    f = m.pdf(X.ravel()).reshape(X.shape); f = np.where(np.isfinite(f), f, 0); s = (f * W).sum(1) * w; fix = np.where(s > 0, np.diff(m.cdf(x)) / np.where(s > 0, s, 1), 1)
    return X, f * W * w[:, None] * np.where(abs(fix - 1) < .2, fix, 1)[:, None]


def costs(m, x):
    "sum t_j^2 and sum int p_j^2 f, for all pairs of edges and all degrees"
    X, fw = cells(m, x); M = len(x); T, Z = np.zeros((2, DEG + 1, M, M)); K = 2 * DEG + 1
    for i in range(M - 1):
        w = x[i + 1:] - x[i]; u = X[i:] - x[i]; pw = fw[i:]; mu = []
        for k in range(K): mu.append(np.cumsum(pw.sum(1)) / w**k); pw = pw * u
        mu = np.array(mu); T[:, i, i + 1:] = np.cumsum([(p @ mu[:DEG + 1])**2 for p in PHI], 0) / w; Z[:, i, i + 1:] = np.cumsum([s @ mu for s in SQ], 0) / w
    return T, Z


def edges(m, M):
    x = grid(m, Table(m), M); x = x[(x == 0) | (x > 1e-40)]; return x[np.r_[True, np.diff(x) > 1e-15 * np.maximum(x[1:], 1e-25)]]


def partition(C):
    "the least sum of C over a path from the first edge to the last, and the path"
    D, B = np.zeros(len(C)), np.zeros(len(C), int)
    for j in range(1, len(C)): v = D[:j] + C[:j, j]; B[j] = v.argmin(); D[j] = v[B[j]]
    p = [len(C) - 1]
    while p[-1]: p.append(B[p[-1]])
    return D[-1], p[::-1]


def units(m, f2, ns=NS, M=500, prices=np.geomspace(3e-9, .1, 34), degrees=(1, 3)):
    x = edges(m, M); T, Z = costs(m, x); X, fw = cells(m, x); fw = fw.ravel(); X = np.clip(X.ravel(), 0, np.nextafter(1, 0)); sp = np.array(m.special()); sp = sp[(sp > 0) & (sp < 1)]
    V = np.array([[f2 + partition(Z[d] / n - T[d] * (1 + 1 / n))[0] for n in ns] for d in range(DEG + 1)]); U = V.copy()
    for d in degrees:
        seen = set()
        for price in prices:
            p = partition(Z[d] * price - T[d])[1]
            for cut in (0, 1):
                e = x[p].copy()
                for q in sp if cut else ():
                    j = int(np.abs(e - q).argmin())
                    if 0 < j < len(e) - 1 and abs(e[j] - q) < .3 * min(e[j] - e[j - 1], e[j + 1] - e[j]): e[j] = q
                knots = tuple(sorted([*e[1:-1], *(q for q in e[1:-1] if cut and q in sp for _ in range(d))]))
                if knots in seen: continue
                seen.add(knots); t = np.r_[[0.] * (d + 1), knots, [1.] * (d + 1)]; w = np.diff(e)[:, None]; y = np.clip((e[:-1, None] + w * X8).ravel(), 0, np.nextafter(1, 0))
                B = BSpline.design_matrix(y, t, d).toarray() * np.sqrt((w * W8).ravel())[:, None]; c = np.linalg.norm(B, axis=0); R = np.linalg.qr(B / c, mode='r')
                P = np.linalg.solve(R.T, (BSpline.design_matrix(X, t, d).toarray() / c).T); th = P @ fw; U[d] = np.minimum(U[d], f2 - th @ th + ((P**2 @ fw).sum() - th @ th) / ns)
    return V, U


def one_bandwidth(m, f2, N=2**18):
    p = np.diff(m.cdf(np.linspace(0, 1, N + 1))); a = dct(p, type=2) / np.sqrt(2); K = N // 4; k = np.arange(1, K)
    A2 = (a[1:K] / np.sinc(k / (2 * N)))**2; v = 1 + a[2 * k] / np.sinc(k / N) / np.sqrt(2) - A2; rest = f2 - 1 - A2.sum(); H = np.geomspace(3 / K, 2, 240); L = np.empty((len(H), len(NS)))
    for i, h in enumerate(H): q = min(K - 1, int(4 / h) + 9); l = np.exp(-(np.pi * k[:q] * h)**2 / 2); L[i] = (1 - l)**2 @ A2[:q] + A2[q:].sum() + rest + l**2 @ v[:q] / NS
    if (L.argmin(0) == 0).any(): assert N < 2**23, 'the best bandwidth is too small'; return one_bandwidth(m, f2, 2**23)
    return L.min(0)


def limits():
    from math import factorial
    from scipy.special import bernoulli
    f = lambda x, s: (1 - .5 * np.cos(2 * np.pi * x), .5 * (2 * np.pi)**s * np.abs(np.cos(2 * np.pi * x + s * np.pi / 2)))
    m = bench.Density('I', [1., 'wave', {'k': 1, 'a': .5, 'phase': 0.}]); x = (np.arange(200000) + .5) / 200000; ns = np.array([1e4, 1e6, 1e8]); assert np.allclose(m.pdf(x[::999]), f(x[::999], 1)[0]); V, U = units(m, 1.125, ns, 900, np.geomspace(1e-11, .1, 60))
    for s in (1, 2, 4):
        C = lambda g, c: (2 * s + 1) / (2 * s) * c**(2 * s / (2 * s + 1)) * (2 * s * g)**(1 / (2 * s + 1))           # squared bias g w^(2s) f^(s)^2, and c numbers per piece
        g = factorial(s)**2 / (factorial(2 * s)**2 * (2 * s + 1)), abs(bernoulli(2 * s)[-1]) / factorial(2 * s); a, b = f(x, s); J = np.mean(a**(2 * s / (2 * s + 1)) * b**(2 / (2 * s + 1))) * ns**(-2 * s / (2 * s + 1))
        print(f'degree {s - 1}: separate pieces C = {C(g[0], s):.4f}, splines C = {C(g[1], 1):.4f}. V and U over their limits at n = 1e4, 1e6, 1e8:', (V[s - 1] / (C(g[0], s) * J)).round(3), (U[s - 1] / (C(g[1], 1) * J)).round(3))


def logpoles():
    "f = (1 + log 1/x)^g / Z on [0,1]. One bandwidth should give n^(-1/2) (log n)^(g-1). The last column is the loss times n^(1/2) over (1 + log 1/h)^(g-1)"
    from scipy.special import gamma, gammaincc
    N = 2**21; K = N // 4; k = np.arange(1, K); n = 10.**np.arange(3, 8); H = np.geomspace(2e-5, .3, 50)
    for g in (.5, 1, 2):
        Q = lambda a, y: np.e * gamma(a + 1) * gammaincc(a + 1, y); x = np.arange(N + 1) / N; F = np.r_[0, Q(g, 1 - np.log(x[1:]))] / Q(g, 1); f2 = Q(2 * g, 1) / Q(g, 1)**2; A2 = (dct(np.diff(F), type=2)[1:K] / np.sqrt(2) / np.sinc(k / (2 * N)))**2
        L = np.array([((1 - np.exp(-(np.pi * k * h)**2 / 2))**2) @ A2 + f2 - 1 - A2.sum() + 1 / (2 * np.sqrt(np.pi) * h * n) for h in H]); h = H[L.argmin(0)]; L = L.min(0)
        print('g =', g, 'exponents', (-np.diff(np.log10(L))).round(3), (L * np.sqrt(n) * (1 - np.log(h))**(1 - g)).round(3))


def table(files):
    R = {}
    for f in files:
        with open(f) as q: R.update(json.load(q))
    R = {i: {k: np.array(v) for k, v in r.items()} for i, r in R.items()}; s = {r['id']: float(r['sobolev']) for r in bench.read('classes.tsv')}; print(len(R), 'densities')
    for name, f in (('U1/V1', lambda r: r['U'][1] / r['V'][1]), ('U3/V3', lambda r: r['U'][3] / r['V'][3]), ('V0/U1', lambda r: r['V'][0] / r['U'][1]), ('U1/U3', lambda r: r['U'][1] / r['U'][3]), ('K/U1', lambda r: r['K'] / r['U'][1])):
        print(name, 'geometric means at n = 1e2..1e6')
        for g, a, b in (('pole', 0, .49), ('jump', .5, .5), ('to 2', .51, 2), ('to 4', 2.01, 4), ('smooth', 4.01, np.inf)): X = np.array([f(r) for i, r in R.items() if a <= s[i] <= b]); print('  ', g, len(X), np.exp(np.log(X).mean(0)).round(2))
    for k, n in enumerate(NS): print(f'n={n:.0e}: cubics lose a third less than lines, splines and separate pieces:', *(sum(r[u][1][k] > 1.5 * r[u][3][k] for r in R.values()) for u in 'UV'), ' K below U1 and U3 by 10 percent:', sum(r['K'][k] < .9 * r['U'][[1, 3], k].min() for r in R.values()))
    print('pole at 0: order, then V0, U1, U3, K at n = 1e6, and their exponents between 1e4 and 1e6')
    for r in bench.select('poles', series='end'):
        b = r['value']; r = R[r['id']]; v = np.array([r['V'][0], r['U'][1], r['U'][3], r['K']]); print('  ', b, [f'{x:.2g}' for x in v[:, 4]], (np.log10(v[:, 2] / v[:, 4]) / 2).round(3))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] in ('limits', 'logpoles'): globals()[a[0]]()
    elif a[0] == 'table': table(a[1:])
    else:
        ids = [i for i, c in bench.read('catalogue.json').items() if c['domain'] == 'I' and not c['special'] and i != 'uniform'][int(a[1])::int(a[2])]; R = {}
        for i in ids: m = bench.density(i); t = Table(m); f2 = float(t.I(t.f**2)); V, U = units(m, f2); R[i] = dict(V=V.tolist(), U=U.tolist(), K=one_bandwidth(m, f2).tolist())      # the table has f2 to 7 digits only
        with open(a[3], 'w') as f: json.dump(R, f)
