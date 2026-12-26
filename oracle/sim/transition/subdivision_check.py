"""Exact local checks for grid-subdivisions.md. Uses the standard library."""
from fractions import Fraction as F
from itertools import accumulate
from math import prod


def paths(n, g):
    """Cell count vectors of size n on g cells, including empty cells."""
    if g == 1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in paths(n-i, g-1):
            yield (i, *rest)


def ramp_optima(counts):
    """Every optimum for the ramp, computed with integer costs scaled by G!."""
    from math import factorial
    g, n = len(counts), sum(counts)
    c = [0, *accumulate(counts)]
    dp = [(0, [()])]
    for j in range(1, g+1):
        best = None
        opts = []
        for i in range(j):
            k = c[j]-c[i]
            # Cost times n^2 G, dropping constants.
            loss = dp[i][0] + g*g*k*k*(factorial(g)//(j-i))-factorial(g)*n*(i+j)*k
            if best is None or loss < best:
                best, opts = loss, []
            if best == loss:
                rate = F(k, j-i)
                opts.extend(p + ((i, j, rate),) for p in dp[i][1])
        dp.append((best, opts))
    return dp[-1][1]


def check_runs():
    refined = different = cases = 0
    for g in range(2, 9):
        for n in range(2, 9):
            for counts in paths(n, g):
                cases += 1
                c = [0, *accumulate(counts)]
                opts = ramp_optima(counts)
                visible = set()
                for p in opts:
                    runs = []
                    for l, r, a in p:
                        if runs and runs[-1][2] == a:
                            refined += a > 0
                            l = runs.pop()[0]
                        runs.append((l, r, a))
                    assert tuple(runs) in opts
                    visible.add(sum(a > 0 for _, _, a in runs))
                    for l, r, a in runs:
                        if not a:
                            continue
                        d = {i: c[i]-c[l]-a*(i-l) for i in range(l, r+1)}
                        for i in range(l+1, r):
                            # Sharp pointwise version of the end-strip test.
                            if n*(i-l)*(r-i) > g*g*a:
                                assert not (-a <= d[i] < 0)
                different += len(visible) > 1
    assert refined
    print(cases, 'samples,', refined, 'neutral merges,', different,
          'samples with different reduced counts')


def check_bridges():
    tests = 0
    for cells in range(2, 8):
        for total in range(1, 10):
            m = F(total, cells)
            # Equal total mean makes the Poisson exponential factors cancel.
            means = [m*F(2*i+1, cells) for i in range(cells)]
            for x in paths(total, cells):
                if all(v >= j*m for j, v in enumerate(accumulate(x), 1)):
                    assert prod((a/m)**k for a, k in zip(means, x)) <= 1
                    tests += 1
    print(tests, 'one-sided bridge likelihood checks')


def check_exponents():
    for alpha in (0, 1, 2, 5, F(1299, 100), 13):
        def power(t):
            return t+(alpha+5*t)/(4+2*alpha)-F(2, 3)-max(0, 5*t-1)
        peak = power(F(1, 5))
        assert power(F(0)) < peak > power(F(1, 3))
        assert peak == F(1, 30)-F(1, 2*(2+alpha))
        assert (peak < 0) == (alpha < 13)


if __name__ == '__main__':
    check_bridges()
    check_runs()
    check_exponents()
