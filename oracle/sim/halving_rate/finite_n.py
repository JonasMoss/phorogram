"""The rule from section 4 of oracle/notes/halving-rate.md on multinomial samples.

f = 1/2 + x, theta = 0.3. Prints m^2 E L and the information bound sum KL / m
against their limits. A sample of fixed size lowers the noise by int f^2 / m, which is
added back in the last column. Run python finite_n.py (under a minute).
"""
import sys

import numpy as np
from check import linear, linear_blind, node, window
from scipy.optimize import brentq

THETA = 0.3
x, wx = np.polynomial.hermite_e.hermegauss(80)
wx = wx / wx.sum()


def choice(u, t):
    """Optimal probability q of a cut."""
    lo, hi = window(t)
    if u <= lo:
        return 0.0
    if u >= hi:
        return 1.0
    e = np.exp(-t * (x * x - u))
    return brentq(lambda q: (wx * (e - 1) / (1 - q + q * e)).sum(), 0, 1 - 1e-12)


def run(K, phase, reps=400, seed=1):
    rng = np.random.default_rng(seed)
    m = 2.0 ** (K + phase)
    n = round(m**3)
    m = n ** (1 / 3)
    top = K + 4  # nodes of level < top may be cut, scaled lengths above 2^(phase - 4)
    cells = 2**top
    e = np.linspace(0, 1, cells + 1)
    F = (e + e * e) / 2
    prob = np.diff(F)
    dev = rng.multinomial(n, prob, size=reps) / n - prob
    risk, info, tree = np.zeros(reps), np.zeros(reps), True
    parent = np.ones((reps, 1), bool)
    for k in range(top):
        size, d = cells >> k, 2.0**-k
        D = dev.reshape(reps, 2**k, 2, size // 2).sum(3)
        V = n * (D[:, :, 1] - D[:, :, 0]) ** 2 / d
        P = prob.reshape(2**k, 2, size // 2).sum(2)
        a = n * (P[:, 1] - P[:, 0]) ** 2 / d
        f = P.sum(1) / d
        q = np.array([choice(ai / fi, THETA * fi) for ai, fi in zip(a, f)])
        open_ = (q > 0) & (q < 1)
        qq = np.where(open_, q, 0.5)
        lo = np.where(open_, np.log(qq / (1 - qq)) - THETA * (V - a), 0)
        p = np.where(open_, 1 / (1 + np.exp(-lo)), q)
        cut = rng.random(p.shape) < p
        tree &= bool((~cut | parent).all())
        parent = np.repeat(cut, 2, axis=1)
        risk += np.where(cut, V, a).sum(1)
        s = np.clip(p, 1e-300, 1 - 1e-16)
        kl = np.where(open_, s * np.log(s / qq) + (1 - s) * np.log((1 - s) / (1 - qq)), 0)
        info += kl.sum(1)
    d = 1 / cells
    risk += n * d * d / 12  # never cut below this: slope 1
    return n, risk.mean() / m, risk.std() / m / reps**0.5, info.mean() / m, info.std() / m / reps**0.5, tree


def fresh():
    """Largest n again, with seeds of its own for each phase."""
    from concurrent.futures import ProcessPoolExecutor
    for phase, seeds in ((0.408, [1000 * w + s for w in (1, 2, 3) for s in range(45)]),
                         (0.25, [7000 * w + s for w in (1, 2) for s in range(45)])):
        with ProcessPoolExecutor(3) as ex:
            out = np.array(list(ex.map(run, [9] * len(seeds), [phase] * len(seeds),
                                       [400] * len(seeds), seeds)))
        n, R, I = out[0, 0], out[:, 1] + 13 / 12 / out[0, 0] ** (1 / 3), out[:, 3]
        print(f"phase {phase} n {n:.0f}: corrected risk {R.mean():.5f}"
              f" ({R.std(ddof=1) / len(R) ** 0.5:.5f}) rate {I.mean():.5f}")


if __name__ == "__main__" and sys.argv[1:] == ["fresh"]:
    fresh()
elif __name__ == "__main__":
    for phase in (0.408, 0.25):
        g, r = linear(phase, THETA)
        b = linear_blind(phase)
        print(f"phase {phase}: blind {b:.4f}, limits: risk {b - g:.4f} rate {r:.5f}")
        for K, batches in ((3, 40), (5, 40), (7, 40), (9, 40)):
            out = [run(K, phase, seed=s) for s in range(batches)]
            n = out[0][0]
            R, _, I, _ = np.array([o[1:5] for o in out]).T
            se = [v.std(ddof=1) / len(v) ** 0.5 for v in (R, I)]
            print(f"  n {n:10d}: risk {R.mean():.4f} ({se[0]:.4f}) rate {I.mean():.5f} ({se[1]:.5f})"
                  f" trees {all(o[5] for o in out)}  corrected risk {R.mean() + 13 / 12 / n ** (1 / 3):.4f}")
