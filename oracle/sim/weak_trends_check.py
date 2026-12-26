"""Independent checks for notes/weak-trends.md. Run with Python 3 and SciPy."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import atan, isqrt, pi, sqrt
from numpy import cos, arange
from numpy.polynomial import Polynomial, legendre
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
    # n=G=8, c=3. The doubled slope scales the unit gain at 6 by four.
    levels = [0, 0, 0, 0, -1, 0, 0, 0, 0]
    assert best_gain(8, range(9), levels, F(3)) == 0
    assert 4*best_gain(8, range(9), levels, F(6)) >= F(2, 9)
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
                bound = isqrt(c.numerator**2 // (12*c.denominator**2))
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

                def outer(i):
                    x = F(i, grid)
                    return (1-x)/c - 1/(c*c*x)

                assert gain == max([F(0)] + [outer(x) + outer(grid-y)
                                             for x in zs for y in zs if x <= y])
                left = max([F(0)] + [outer(x) for x in zs])
                right = max([F(0)] + [outer(grid-y) for y in zs])
                assert gain == left + right
                cases += 1
    print(f"Limiting gain bounds, {cases} zero set and scale pairs checked")


def integrate(f):
    return quad(f, 0, 1, epsabs=1e-12, epsrel=1e-12)[0]


def projection_check():
    # Compare the bridge endpoint integral with (3) on asymmetric and
    # nonmonotone polynomials as well as the straight line. F=t(1-t)p, h=F'.
    x = Polynomial([0., 1.])
    # In the endpoint formula l=v² and the left endpoint is (1-l)u
    # with u arcsine. Both integrands are low degree polynomials after
    # dividing the primitive difference by l.
    v, weights = legendre.leggauss(24)
    lengths = ((1+v[:, None])/2)**2
    u = (1 + cos(pi*(arange(16)+0.5)/16))/2
    left = (1-lengths)*u
    for p in (Polynomial([-0.5]), x, x*x-x+0.1, 3*x**3-2*x+0.5):
        primitive = x*(1-x)*p
        slope = primitive.deriv(2)
        average = (primitive(left+lengths)-primitive(left))/lengths
        direct = weights @ (average**2).mean(axis=1) / 2

        # y=sqrt(1-exp(-d)), r=exp(-d/2). Use the Green kernel source
        # -a h' dt with a=sqrt(t(1-t)) for the translated inner product.
        def correlation(y):
            r = sqrt(1-y*y)

            def integrand(t):
                den = t+(1-t)*r*r
                return -slope(t)*t*(1-t)*r*p(t/den)/den

            return quad(integrand, 0, 1, epsabs=1e-10)[0]

        translated = 8/(3*pi)*integrate(correlation)
        assert abs(translated-direct) < 1e-9, (translated, direct)
        if p.degree() == 0:
            assert abs(direct-1/15) < 1e-12
        print(f"Primitive degree {primitive.degree()}, projection {direct:.10f}, "
              f"absolute discrepancy {abs(translated-direct):.2g}")


def exact_mean(c):
    # s=s_max*(1-t^4) removes the fourth-root singularity. Difference
    # of the endpoints divided by x_-(1-x_+) is tan(angle)^2.
    base = 2/sqrt(c)
    height = (1-4/c)/(1+base)
    top = height/c

    def integrand(t):
        z = height*t**4
        gap = sqrt(z*(2*base+z))
        left, right = (base+z-gap)/2, (base+z+gap)/2
        return 16/pi*top*t**3*atan(sqrt(gap/(left*(1-right))))

    return integrate(integrand)


def constants():
    print(f"Sharp supremum {1/(1-8/(3*pi)):.10f}")
    for excess in (4, 2, 1, 0.1, 0.001, 0.00001):
        c = 4 + excess
        a = sqrt(excess/c)
        # Integrate the CDF against the negative derivative of M.
        mean = integrate(lambda x: (4/pi)*atan(sqrt(a*x)) *
                         8*a*a*x / (c*c*(1-(a*x)**2)**2))
        exact = exact_mean(c)
        assert mean <= exact <= (1+a)*mean
        print(f"c={c:g}, mean gain {exact:.10g}, risk ratio {1/(1-12*exact):.10f}")
        ratio = mean * 5*pi*sqrt(2) / excess**1.25
        print(f"c={c:g}, gain / leading term in [{ratio:.6f}, {(1+a)*ratio:.6f}]")
    assert abs(ratio-1) < 0.002


if __name__ == "__main__":
    empirical_check()
    limiting_check()
    projection_check()
    constants()
