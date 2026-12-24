"""Independent rational integration, exhaustive global checks and timing study."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from time import perf_counter
import numpy as np
from rank_one import design, fit, solve
from string_score import selector


def objective(count, k, cuts, gamma):
    # Fit the best affine function on each block by its two moments,
    # then integrate the squared difference on each bin directly.
    n, G = sum(count), len(count)
    t = [F(i, G) for i in cuts]
    h = [F(sum(count[i:j]), n)/(b-a)
         for i, j, a, b in zip(cuts, cuts[1:], t, t[1:])]
    cost = gamma*sum(abs(x-y) for x, y in zip(h, h[1:]))
    for r in range(k):
        center = F(2*r+1, 2*k)
        lo, hi = cuts.index(r*G//k), cuts.index((r+1)*G//k)
        bins = [(t[i]-center, t[i+1]-center, h[i]) for i in range(lo, hi)]
        mean = k*sum((b-a)*v for a, b, v in bins)
        slope = 6*k**3*sum((b*b-a*a)*v for a, b, v in bins)
        for a, b, v in bins:
            left, right = v-mean-slope*a, v-mean-slope*b
            cost += (b-a)*(left**2+left*right+right**2)/6
    return cost


def check():
    rng = np.random.default_rng(123)
    for it in range(300):
        G = int(rng.choice([6, 8, 9, 10, 12]))
        d = int(rng.choice([j for j in range(1, G+1) if G%j == 0]))
        k = int(rng.choice([j for j in range(1, d+1) if d%j == 0]))
        B = int(rng.integers(d, G+3))
        count = rng.integers(0, [2, 6, 20][it%3], size=G).tolist()
        if it%19 == 0 or not sum(count):
            count = [1]*G
        gamma = [0, F(1, 200), F(1, 3), F(0.00173)][it%4]
        pins = set(range(0, G+1, G//d))
        free = set(range(1, G))-pins
        best = min(objective(count, k, sorted(pins.union(s)), gamma)
                   for j in range(min(B, G)-d+1) for s in combinations(free, j))
        ans = solve(count, k, d, B, gamma)
        assert pins.issubset(ans.cuts) and len(ans.cuts)-1 <= B
        assert best == ans.score == objective(count, k, ans.cuts, gamma), (it, ans, best)
    for n in (2, 64, 125, 512, 4096, 32768):
        x = np.sqrt(rng.random(n))
        count, k, d, B, _ = design(x, 1)
        assert (k, d) == selector(np.array(count))
        for lam in (.01, 1):
            t, h = fit(x, lam)
            assert np.allclose(h*np.diff(t), np.histogram(x, t)[0]/n)
            assert len(h) <= (1 if lam == .01 else B)
    print("300 exact exhaustive checks and 12 end-to-end checks passed", flush=True)


def bench():
    rng = np.random.default_rng(921)
    for n in (125, 1000, 4096, 32768, 100000, 1000000):
        if n == 100000:
            rng = np.random.default_rng(930)
        count, k, d, B, _ = design(np.sqrt(rng.random(n)), 1)
        G = len(count)
        paths = sum(comb(G-d, j) for j in range(B-d+1))
        for c in (0, 1):
            gamma = F(c*n**(-.75))
            times = []
            for _ in range(3):
                start = perf_counter()
                ans = solve(count, k, d, B, gamma)
                times.append(perf_counter()-start)
            assert ans.score == objective(count, k, ans.cuts, gamma)
            print(n, G, k, d, B, f"{paths:.3g}", c, len(ans.cuts)-1,
                  ans.max_hull, ans.generated, round(np.median(times)*1000, 2), flush=True)


if __name__ == "__main__":
    check()
    bench()
