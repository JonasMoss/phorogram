"""Numerical checks for oracle/notes/menu-arithmetic.md, unit model f = |f'| = 1.

Run python check.py (numpy, under a minute).
1. The menu halves plus (p, 1-p): least extra blind cost of the other choice at the root,
   at lengths where an equal grid of the best width t0 is available.
2. p = 1/4: the trees T_m of section 3, their extra cost and their overlap per bin,
   against the limit 2/3 + 9^-i / 3 for m' - m large.
"""
import sys
from fractions import Fraction as Fr
from math import log

import numpy as np

sys.setrecursionlimit(100000)
T0 = 6 ** (1 / 3)
K = 1.5 / T0


def solver(p):
    """B(h) for h = t0 * x with x rational, menu halves and (p, 1-p)."""
    memo = {}

    def bins(x):
        return (T0 * float(x)) ** 3 / 12 + 1

    def B(x):
        if x not in memo:
            best = bins(x)
            if x > Fr(1, 2):
                best = min(best, 2 * B(x / 2), B(p * x) + B((1 - p) * x))
            memo[x] = best
        return memo[x]

    return B


def conversion(x, i, a=Fr(0)):
    """Knots of the conversion of a piece of length x (unit t0) that has i factors 3 to go,
    with the pattern (1/4, 3/4). Pieces of length at most 1 are bins."""
    if x <= 1:
        return [a + x]
    if i == 0:
        n = int(x)
        assert n == x
        return [a + j + 1 for j in range(n)]
    return conversion(x / 4, i, a) + conversion(3 * x / 4, i - 1, a + x / 4)


def tree(m, h, i):
    s = h / 2**m
    cell = conversion(s, i)
    return np.array([float(k * s + c) for k in range(2**m) for c in cell])


def overlap(a, b):
    a, b = np.r_[0, a], np.r_[0, b]
    u = np.union1d(np.round(a, 8), np.round(b, 8))
    d, x = np.diff(u), (u[1:] + u[:-1]) / 2
    la = np.diff(a)[np.clip(np.searchsorted(a, x) - 1, 0, len(a) - 2)]
    lb = np.diff(b)[np.clip(np.searchsorted(b, x) - 1, 0, len(b) - 2)]
    return (d * d / la / lb).sum()


if __name__ == "__main__":
    print("1. extra cost of the other choice at the root: total, and per unit of length")
    for name, p, lengths in (
        ("1/4", Fr(1, 4), [Fr(2**j, 3) for j in (4, 8, 12, 16, 24, 32)]),
        ("1/3", Fr(1, 3), [Fr(3**j) for j in (2, 4, 7, 10, 15, 20)]),
        ("2/5", Fr(2, 5), [Fr(2**j) for j in (4, 8, 12, 16, 24, 32)]),
        ("3/10", Fr(3, 10), [Fr(2**j) for j in (4, 8, 12, 16, 24, 32)]),
    ):
        B, out = solver(p), []
        for x in lengths:
            d = abs(2 * B(x / 2) - B(p * x) - B((1 - p) * x))
            out.append(f"{float(x):.2g}: {d:.3g}, {d / T0 / float(x):.2g}")
        print("  ", name, " | ".join(out))
    print("2. p = 1/4, h = 2^j/3^i bins of width t0")
    for i, j, ms in ((1, 20, (0, 4, 8)), (2, 24, (0, 5, 10)), (2, 24, (0, 9, 11))):
        h = Fr(2**j, 3**i)
        T = [tree(m, h, i) for m in ms]
        cost = [((np.diff(np.r_[0, t]) * T0) ** 3 / 12 + 1).sum() for t in T]
        ov = [overlap(T[a], T[b]) / float(h) for a, b in ((0, 1), (0, 2), (1, 2))]
        print(f"   i {i} h/t0 {float(h):.0f}: extra cost per length",
              " ".join(f"{c / float(h) / T0 - K:.1e}" for c in cost),
              " overlap per bin", " ".join(f"{o:.4f}" for o in ov), f" limit {2 / 3 + 9.0**-i / 3:.4f}")
