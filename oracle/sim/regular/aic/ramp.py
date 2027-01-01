"""What does classical AIC for equal bins lose at ordinary sample sizes?

Checks the limits of regular-ranking.md section 15.15 for f(x)=1/2+x on [0,1]. The loss is
KL(f, G_m), where G_m is the histogram, with uniform mass 1/n mixed in if some bin is empty.
All counts m=1..M are searched. No AIC choice came near M. The best fixed risk R* is the least
sample mean over m, from the same samples. Used in oracle/entries/regular.md
and oracle/survey.md. Run: python3 ramp.py > ramp.csv
Takes a few minutes on one core.
"""
from math import log, sqrt

import numpy as np

rng = np.random.default_rng(1)


def F(u):
    """Antiderivative of u log u."""
    return u * u / 2 * log(u) - u * u / 4


ENTROPY = F(1.5) - F(0.5)  # integral of f log f

print("n,samples,M,best_fixed_count,largest_aic_count,gain_over_g,gain_se,"
      "cost_over_g,cost_se,cost_over_gain,aic_over_hindsight")
for n, M, reps in ((1000, 120, 6000), (10000, 150, 3000), (100000, 200, 1500)):
    L, S = np.empty((reps, M)), np.empty((reps, M))
    for r in range(reps):
        x = np.sort(-0.5 + np.sqrt(0.25 + 2 * rng.random(n)))
        for m in range(1, M + 1):
            e = np.arange(m + 1) / m
            u = np.diff(np.searchsorted(x, e, side="right")) / n
            p = np.diff(e / 2 + e * e / 2)
            full = u > 0
            S[r, m - 1] = -(u[full] * np.log(m * u[full])).sum() + (m - 1) / n
            v = u if full.all() else (1 - 1 / n) * u + 1 / (n * m)
            L[r, m - 1] = ENTROPY - (p * np.log(m * v)).sum()
    k = L.mean(0).argmin()
    pick = S.argmin(1)
    aic, best = L[np.arange(reps), pick], L.min(1)
    gain, cost = L[:, k] - best, aic - L[:, k]
    a = (n * log(3) / 6) ** (1 / 3)
    g = sqrt(a * log(a)) / (2 * n)
    print(f"{n},{reps},{M},{k + 1},{pick.max() + 1},{gain.mean() / g:.3f},"
          f"{gain.std() / g / sqrt(reps):.3f},{cost.mean() / g:.3f},{cost.std() / g / sqrt(reps):.3f},"
          f"{cost.mean() / gain.mean():.2f},{aic.mean() / best.mean():.3f}", flush=True)
