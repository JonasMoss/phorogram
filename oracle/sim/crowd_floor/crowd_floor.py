"""The pruned tree with two floors on the counts, at a pole.

Density (1-b) x^(-b) on [0,1]. An interval may be cut if N >= K log n ("log"), or if
N >= K (1 + log Z) ("crowd"), where Z counts the dyadic intervals of the same length
with at least N/4 observations. Here K = 6 and the price is lam * N / (n^2 |I|), lam = 6. Prints the mean loss L,
L / M with M = n^(-(1-2b)/(1-b)). Usage: crowd_floor.py b
"""
import sys
import numpy as np


def levels(x, n):
    J = int(2 * np.log2(n))
    k = np.sort(np.ldexp(x, J).astype(np.int64).clip(max=2**J - 1))
    k, c = np.unique(k, return_counts=True)
    out = [(k, c)]
    for _ in range(J):
        k = k >> 1
        at = np.flatnonzero(np.r_[True, k[1:] != k[:-1]])
        k, c = k[at], np.add.reduceat(c, at)
        out.append((k, c))
    return out[::-1]


def loss(lev, n, b, lam, K, crowd):
    mass = lambda a: a ** (1 - b)
    S = D = None                      # best score and change of loss, of the level below
    for j in range(len(lev) - 1, -1, -1):
        k, c = lev[j]
        s, d = np.zeros(len(k)), np.zeros(len(k))
        if j < len(lev) - 1:
            k1, c1 = lev[j + 1]
            left = np.zeros(len(k), np.int64)
            up = np.searchsorted(k, k1 >> 1)
            ev = (k1 & 1) == 0
            left[up[ev]] = c1[ev]
            ss = np.bincount(up, S, len(k)); dd = np.bincount(up, D, len(k))
            h = np.ldexp(1., -j)
            sc = np.sort(c)
            Z = len(c) - np.searchsorted(sc, c / 4)
            ok = c >= (K * (1 + np.log(Z)) if crowd else K * np.log(n))
            right = c - left
            P = mass((k + 1) * h) - mass(k * h); Pl = mass((k + .5) * h) - mass(k * h)
            score = ((right - left) ** 2 - lam * c) / (n * n * h) + ss
            g = lambda N, P, h: N * N / (n * n * h) - 2 * N * P / (n * h)
            dl = g(left, Pl, h / 2) + g(right, P - Pl, h / 2) - g(c, P, h) + dd
            cut = ok & (score > 0)
            s[cut], d[cut] = score[cut], dl[cut]
        S, D = s, d
    L = (1 - b) ** 2 / (1 - 2 * b) - 1 + D[0]
    return L


def main():
    b, lam = float(sys.argv[1]), 6
    rng = np.random.default_rng(20270101)
    r = (1 - 2 * b) / (1 - b)
    for e, reps in ((3, 2000), (4, 1000), (5, 400), (6, 80), (7, 12)):
        n = 10 ** e
        res = {}
        for _ in range(reps):
            lev = levels(rng.random(n) ** (1 / (1 - b)), n)
            for name, K, crowd in (("log", 6, False), ("crowd", 6, True)):
                res.setdefault(name, []).append(loss(lev, n, b, lam, K, crowd))
        print(f"b={b} n=1e{e} samples={reps} ", "  ".join(
            f"{k}: L/M={np.mean(v)*n**r:.3f} ({np.std(v)/len(v)**.5*n**r:.3f})" for k, v in res.items()), flush=True)


main()
