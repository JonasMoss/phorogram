"""Prototype for version 2: units for smooth estimators, for densities on [0,1]. By an AI agent. No human has read this.

    python3 pieces.py limits                 # the degrees 0, 1 and 3 against their limits C_s J_s n^(-2s/(2s+1)), s = degree + 1. Degree 0 needs more than the 900 edges at n = 1e10
    python3 pieces.py run PART OF OUT        # all densities of version 1 on [0,1] with index PART modulo OF. Three parts at once take about a minute
    python3 pieces.py table OUT ...          # the numbers in README.md

V^(d): least mean loss of pieces of degree d on a partition fixed before the data. With orthonormal polynomials p_0..p_d of a bin and t_j = int p_j f, the projection of the sample has the mean loss
int f^2 - sum t_j^2 + (sum int p_j^2 f - sum t_j^2)/n on this bin. K: least mean loss of the Gaussian kernel with reflection at 0 and 1 and one bandwidth, exactly, in cosines."""
import json, os, sys
import numpy as np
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


def least(m, f2, ns=NS, M=500):
    x = grid(m, Table(m), M); x = x[(x == 0) | ((x > 1e-40) & (np.r_[1, np.diff(x)] > 1e-15 * np.maximum(x, 1e-25)))]; T, Z = costs(m, x); out = np.zeros((DEG + 1, len(ns)))
    for d in range(DEG + 1):
        for k, n in enumerate(ns):
            C = Z[d] / n - T[d] * (1 + 1 / n); D = np.zeros(len(x))
            for j in range(1, len(x)): D[j] = (D[:j] + C[:j, j]).min()
            out[d, k] = f2 + D[-1]
    return out


def one_bandwidth(m, f2, N=2**18):
    p = np.diff(m.cdf(np.linspace(0, 1, N + 1))); a = dct(p, type=2) / np.sqrt(2); K = N // 4; k = np.arange(1, K)
    A = a[1:K] / np.sinc(k / (2 * N)); v = 1 + a[2 * k] / np.sinc(k / N) / np.sqrt(2) - A**2; rest = f2 - 1 - A @ A; out = np.full(len(NS), np.inf)
    for h in np.geomspace(3 / K, 2, 240): l = np.exp(-(np.pi * k * h)**2 / 2); out = np.minimum(out, (1 - l)**2 @ A**2 + rest + l**2 @ v / NS)
    return out


def limits():
    from math import factorial
    f = lambda x, s: (1 - .5 * np.cos(2 * np.pi * x), .5 * (2 * np.pi)**s * np.abs(np.cos(2 * np.pi * x + s * np.pi / 2)))
    m = bench.Density('I', [1., 'wave', {'k': 1, 'a': .5, 'phase': 0.}]); x = (np.arange(200000) + .5) / 200000; ns = np.array([1e4, 1e7, 1e10]); assert np.allclose(m.pdf(x[::999]), f(x[::999], 1)[0]); L = least(m, 1.125, ns, 900)
    for s in (1, 2, 4):
        g = factorial(s)**2 / (factorial(2 * s)**2 * (2 * s + 1)); C = (2 * s + 1) / 2 * (2 * g)**(1 / (2 * s + 1)); a, b = f(x, s); J = np.mean(a**(2 * s / (2 * s + 1)) * b**(2 / (2 * s + 1)))
        print(f'degree {s - 1}: C = {C:.4f}, V over its limit at n = 1e4, 1e7, 1e10:', (L[s - 1] / (C * J * ns**(-2 * s / (2 * s + 1)))).round(3))


def table(files):
    R = {}; [R.update(json.load(open(f))) for f in files]; R = {i: {k: np.array(v) for k, v in r.items()} for i, r in R.items() if i != 'uniform'}; s = {r['id']: float(r['sobolev']) for r in bench.read('classes.tsv')}; print(len(R), 'densities')
    q = np.array([r['L'][0] / bench.curve(i, 'V')[::2] for i, r in R.items()]); print('degree 0 over V_n of version 1, median, 95 percent, most:', *(x.round(3) for x in (np.median(q, 0), np.percentile(q, 95, axis=0), q.max(0))))
    for name, f in (('V0/V1', lambda r: r['L'][0] / r['L'][1]), ('V1/V3', lambda r: r['L'][1] / r['L'][3]), ('K/V1', lambda r: r['K'] / r['L'][1]), ('K/V0', lambda r: r['K'] / r['L'][0])):
        print(name, 'geometric means at n = 1e2..1e6')
        for g, a, b in (('pole', 0, .49), ('jump', .5, .5), ('to 1', .51, 1), ('to 2', 1.01, 2), ('to 4', 2.01, 4), ('smooth', 4.01, np.inf)):
            X = np.array([f(r) for i, r in R.items() if a <= s[i] <= b]); print('  ', g, len(X), np.exp(np.log(X).mean(0)).round(2))
    for k, n in enumerate(NS): X = [i for i, r in R.items() if r['L'][1][k] > 1.5 * r['L'][3][k]]; print(f'n={n:.0e}: degree 3 beats degree 1 by half for {len(X)}. K beats all four degrees by 10 percent for', sum(r['K'][k] < .9 * r['L'][:, k].min() for r in R.values()))
    print('pole at 0: order, exponents between 1e4 and 1e6 of V0, V1, V3, K, and expected for the pieces and for K. Then the values at 1e6')
    for r in bench.select('poles', series='end'):
        b = float(r['value']); r = R[r['id']]; v = np.array([r['L'][0], r['L'][1], r['L'][3], r['K']]); print('  ', b, (np.log10(v[:, 2] / v[:, 4]) / 2).round(3), round((1 - 2 * b) / (1 - b), 3), round((1 - 2 * b) / (2 - 2 * b), 3), [f'{x:.2g}' for x in v[:, 4]])


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'limits': limits()
    elif a[0] == 'table': table(a[1:])
    else:
        ids = [i for i, c in bench.read('catalogue.json').items() if c['domain'] == 'I' and not c['special']][int(a[1])::int(a[2])]; R = {}
        for i in ids: m, f2 = bench.density(i), bench.numbers(i)['f2']; R[i] = dict(L=least(m, f2).tolist(), K=one_bandwidth(m, f2).tolist())
        with open(a[3], 'w') as f: json.dump(R, f)
