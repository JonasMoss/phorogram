"""Numerical checks for oracle/notes/menu-rate.md, all in the unit model f = |f'| = 1.

Run python check.py (numpy and scipy, under a minute).
1. One pattern: constants. 2. Exact sum over the 40 percent tree, averaged over size.
3. The menu 40-60: rho_h / h for uniform orientations and for the best law, and bounds.
4. The same menu: Monte Carlo of the Lagrangian at small theta against theta * rho_h.
"""
import itertools
import os
import sys

import numpy as np
from scipy.special import gammaln

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "halving_rate"))
from check import node  # noqa: E402


def constants(pattern):
    p = np.array(pattern)
    k = len(p)
    mu = -(p * np.log(p)).sum()
    t = ((k - 1) * 12 / (1 - (p**3).sum())) ** (1 / 3)
    c = (k - 1) / (18 * mu * t)
    return mu, t, 3 * (k - 1) / (2 * mu * t), c, 3 * (c / 4) ** (1 / 3)


def pattern_sum(theta, p=0.4):
    """Gain and rate over the tree with fraction p, sizes exp(10) to exp(12) averaged."""
    U = np.exp(np.linspace(np.log(0.5), np.log(4), 800))
    N = np.array([node(u, theta) for u in U])
    i, j = np.meshgrid(np.arange(60), np.arange(60), indexing="ij")
    out = []
    for lh in np.linspace(10, 12, 800):
        h = lh + i * np.log(p) + j * np.log(1 - p)
        u = np.log(p * (1 - p) / 4) + 3 * h
        k = (u > np.log(0.5)) & (u < np.log(4))
        w = np.exp(gammaln(i + j + 1) - gammaln(i + 1) - gammaln(j + 1) + h - lh)[k] / np.exp(h[k])
        u = np.exp(u[k])
        out.append(((w * (np.minimum(1, u) - np.interp(u, U, N[:, 0]))).sum(),
                    (w * np.interp(u, U, N[:, 1])).sum()))
    return np.mean(out, 0)


def orientations(h, p=0.4):
    """Knots of all orientations of the blind optimal tree of the menu {p, 1-p}."""
    if p * (1 - p) * h**3 / 4 <= 1:
        return [(h,)]
    out = []
    for q in (p, 1 - p):
        for a in orientations(q * h, p):
            for b in orientations((1 - q) * h, p):
                out.append(a + tuple(q * h + x for x in b))
    return out


def gram(T):
    """<Q_T, Q_T'> = sum over pairs of bins of overlap^2 / (product of lengths)."""
    L = [np.r_[0, t] for t in T]
    G = np.empty((len(T), len(T)))
    for i, a in enumerate(L):
        for j in range(i, len(L)):
            b = L[j]
            ov = np.clip(np.minimum(a[1:, None], b[None, 1:]) - np.maximum(a[:-1, None], b[None, :-1]), 0, None)
            G[i, j] = G[j, i] = (ov**2 / np.diff(a)[:, None] / np.diff(b)[None]).sum()
    return G


def draw(h, rng, p=0.4):
    """Lengths of the bins, left to right, for one uniform orientation."""
    if p * (1 - p) * h**3 / 4 <= 1:
        return [h]
    q = p if rng.random() < 0.5 else 1 - p
    return draw(q * h, rng, p) + draw((1 - q) * h, rng, p)


def pair_overlap(a, b):
    """<Q, Q'> for two partitions of the same interval given by their knots, 0 included."""
    u = np.union1d(np.round(a, 9), np.round(b, 9))
    d, x = np.diff(u), (u[1:] + u[:-1]) / 2
    la = np.diff(a)[np.clip(np.searchsorted(a, x) - 1, 0, len(a) - 2)]
    lb = np.diff(b)[np.clip(np.searchsorted(b, x) - 1, 0, len(b) - 2)]
    return (d * d / la / lb).sum()


def overshoot(rng, size, p=0.4):
    """Stationary overshoot of the walk with steps -log p, -log(1-p)."""
    s = -np.log([p, 1 - p])
    w = np.array([p, 1 - p]) * s
    return s[(rng.random(size) > w[0] / w.sum()).astype(int)] * rng.random(size)


def uniform_large(h0, pairs, seed=1):
    """Mean of (|U_h| - ||E Q||^2) / h for uniform orientations, h = h0 exp(-overshoot)."""
    rng, v = np.random.default_rng(seed), []
    for h in h0 * np.exp(-overshoot(rng, pairs)):
        a, b = (np.r_[0, np.cumsum(draw(h, rng))] for _ in range(2))
        v.append((len(a) - 1 - pair_overlap(a, b)) / h)
    return np.mean(v), np.std(v) / pairs**0.5


def upper(p, n=2000):
    """1/(mu t*) - int g^2, the explicit upper bound for rho_S, by midpoints."""
    mu, t0 = constants((p, 1 - p))[:2]
    s = np.sort(-np.log([p, 1 - p]))
    y = np.r_[(np.arange(n) + 0.5) / n * s[0], s[0] + (np.arange(n) + 0.5) / n * (s[1] - s[0])]
    w = np.r_[np.full(n, s[0] / n), np.full(n, (s[1] - s[0]) / n) * min(p, 1 - p)] / mu
    t = t0 * np.exp(-y)
    a, b = np.minimum(t[:, None], t[None]), np.maximum(t[:, None], t[None])
    return 1 / (mu * t0) - w @ ((1 - a / (3 * b)) / b) @ w


def best_law(G, steps=20000):
    """min over q of q'Gq (Frank-Wolfe with exact line search); returns value and duality gap."""
    q = np.ones(len(G)) / len(G)
    for _ in range(steps):
        g = G @ q
        i, v = g.argmin(), q @ g
        if v - g[i] < 1e-4:
            break
        d = -q.copy()
        d[i] += 1
        q = q + min(1, (v - g[i]) / (d @ G @ d)) * d
    return q @ G @ q, q @ G @ q - (G @ q).min()


def slope(h, theta, paths=40000, seed=1):
    """(mean loss - Lagrangian value) / theta for uniform orientations, by simulation."""
    T = orientations(h)
    knots = np.unique(np.round([x for t in T for x in t], 10))
    rng = np.random.default_rng(seed)
    W = np.cumsum(rng.standard_normal((paths, len(knots))) * np.sqrt(np.diff(np.r_[0, knots])), 1)
    N = np.empty((paths, len(T)))
    for j, t in enumerate(T):
        k = np.searchsorted(knots, np.round(t, 10))
        w = np.diff(np.c_[np.zeros(paths), W[:, k]], axis=1)
        N[:, j] = (w * w / np.diff(np.r_[0, t])).sum(1)
    m = N.mean(1, keepdims=True)
    x = np.log(np.exp(-theta * (N - m)).mean(1)) / theta**2
    return x.mean(), x.std() / paths**0.5


if __name__ == "__main__":
    print("1. pattern: mu, t*, blind constant, c, C with gain ~ C (int f^(8/3)|f'|^(2/3))^(1/3) r^(2/3)")
    for p in ((0.5, 0.5), (0.4, 0.6), (0.3, 0.7), (1 / 3,) * 3, (0.2, 0.3, 0.5)):
        print("  ", np.round(p, 3), *("%.4f" % x for x in constants(p)))
    print("2. one fraction 0.4, average over sizes: gain / (C r^(2/3))")
    for t in (0.05, 0.1, 0.2, 0.3):
        g, r = pattern_sum(t)
        print(f"   theta {t}: {g / constants((0.4, 0.6))[4] / r ** (2 / 3):.4f}")
    print("3. menu 40-60: h, orientations, rho_h/h uniform, best, gap/h")
    for h in (4, 6, 8, 9, 10, 11, 12):
        T = orientations(h)
        if len(T) > 600:
            continue
        G = gram(T)
        n = len(T[0])
        v, gap = best_law(G)
        print(f"   {h} {len(T)} {(n - G.mean()) / h:.4f} {(n - v) / h:.4f} {gap / h:.0e}")
    print("   uniform orientations at stationary sizes below h0: lower bounds for rho_S")
    for h0, pairs in ((100, 4000), (400, 2000), (1600, 800), (6400, 200)):
        print("   %5d %.4f (%.4f)" % (h0, *uniform_large(h0, pairs)))
    print("   explicit upper bound:", *("p %.2f: %.4f" % (p, upper(p)) for p in (0.45, 0.4, 0.3, 0.2)))
    print("4. (mean - Lagrangian)/theta for h = 9, uniform law, against rho_h")
    T = orientations(9)
    print(f"   rho_h {len(T[0]) - gram(T).mean():.4f}")
    for t in (0.02, 0.05, 0.1, 0.2):
        print("   theta %.2f: %.4f (%.4f)" % (t, *slope(9, t)))
