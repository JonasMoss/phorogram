"""Independent checks for notes/weak-trends.md. Run with Python 3 and SciPy."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import atan, pi, sqrt
from scipy.integrate import quad


def best_gain(grid, cuts, levels, c):
    """Exact gain over one bin for h(t)=t-1/2. Levels are cumulative labels."""
    score = {0: F(0)}
    for j in cuts[1:]:
        def value(i):
            left, right = F(i, grid), F(j, grid)
            mass = (levels[j] - levels[i]) / c
            return score[i] + mass * (left + right - 1) - mass**2 / (right - left)

        score[j] = max(map(value, score))
    return score[grid]


def empirical_check():
    total = 0
    for n, grid in [(1, 4), (2, 6), (3, 6), (4, 8), (5, 10)]:
        cuts = list(range(grid + 1))
        for sample in combinations_with_replacement(range(grid), n):
            levels = [(grid // n) * sum(x < j for x in sample) - j for j in cuts]
            # For G=4 and c=4 the positive-slope density is still valid.
            assert best_gain(grid, cuts, levels, F(4)) == 0
            total += 1
    print(f"Aligned grid threshold, {total} sample count vectors checked")


def limiting_check():
    # Exact bin gains for arbitrary zero sets on an 8-cell mesh. Allow
    # unrestricted integer labels via a finite cumulative energy bound.
    grid = 8
    cases = 0
    for c in (F(4), F(17, 4), F(5), F(8)):
        for count in range(grid):
            for zs in combinations(range(1, grid), count):
                cuts = (0, *zs, grid)
                scores = {0: {0: F(0)}}
                # A winner has sum |k| <= c/sqrt(3) and total zero.
                bound = int(float(c) / (2 * sqrt(3)))
                for j in cuts[1:]:
                    best = {}
                    for y in range(-bound, bound + 1) if j < grid else [0]:
                        best[y] = max(
                            s + (y-x)/c * F(i+j-grid, grid)
                            - ((y-x)/c)**2 * F(grid, j-i)
                            for i, states in scores.items() for x, s in states.items()
                        )
                    scores[j] = best
                gain = scores[grid][0]
                d = min(abs(F(2*i, grid) - 1) for i in cuts)
                m = F(0) if d == 1 else max(0, 1/c - 4/(c*c*(1-d*d)))
                assert (gain > 0) == (m > 0)
                assert m <= gain and (gain-m)**2 <= (1-4/c)*m*m
                cases += 1
    print(f"Limiting gain bounds, {cases} zero set and scale pairs checked")


def integrate(f):
    return quad(f, 0, 1, epsabs=1e-12, epsrel=1e-12)[0]


def constants():
    # For the linear trend u is proportional to sech(x/2), so
    # C_u(d)/C_u(0) = (d/2)/sinh(d/2). Integrate (3) by substituting
    # y=sqrt(1-exp(-d)). Use the equivalent kernel Green formula:
    # <u,tau_d u>_E = int a(x)^3 a(x+d) dx / 2.
    def correlation(y):
        r = sqrt(1-y*y)
        # t=logistic(x), a(x+d)/a(x)=r/(t+(1-t)r²).
        return integrate(lambda t: t*(1-t)*r / (2*(t+(1-t)*r*r)))

    projected = 8/(3*pi) * integrate(correlation)
    assert abs(projected - 1/15) < 1e-10
    print(f"Linear projection {projected:.10f}, risk ratio {1/(1-12*projected):.8f}")
    print(f"Sharp supremum {1/(1-8/(3*pi)):.10f}")
    for excess in (0.1, 0.001, 0.00001):
        c = 4 + excess
        a = sqrt(excess/c)
        # Integrate the CDF against the negative derivative of M.
        mean = integrate(lambda x: (4/pi)*atan(sqrt(a*x)) *
                         8*a*a*x / (c*c*(1-(a*x)**2)**2))
        ratio = mean * 5*pi*sqrt(2) / excess**1.25
        print(f"c={c:g}, gain / leading term in [{ratio:.6f}, {(1+a)*ratio:.6f}]")
    assert abs(ratio-1) < 0.002


if __name__ == "__main__":
    empirical_check()
    limiting_check()
    constants()
