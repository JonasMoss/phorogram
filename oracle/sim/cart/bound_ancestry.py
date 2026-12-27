"""Rational bounds for the deterministic reduction in cart-ancestry.md.

No paths, input data, random generator or numerical integration. The printed
decimals are for orientation. All decisions below use exact rational numbers.
"""
from decimal import Decimal
from fractions import Fraction as Q
from math import factorial

N = 770 * 1024
h = Q(1, 1024)


def exp_lower(x):
    assert x >= 0
    return sum(x**j / factorial(j) for j in range(100))


def mills(z):
    # 1/sqrt(2 pi) < 2/5, since pi > 25/8.
    assert z > 0
    return Q(2, 5) / (z * exp_lower(z*z/2))


def guards():
    z = Q("5.86")
    assert 770 * z*z < Q("162.84")**2
    span = 8 * mills(z)
    slope = 4 * N * mills(Q(9))
    # W' differs from W by less than a millionth. A one-cell bridge
    # crossing an additional 0.999 above both ends suffices here.
    assert h*h < Q("0.000001")
    assert 2 * Q(".999")**2 / h > 2000
    upward = Q(N, 2**2000)
    # E exp(-64 U |Z|) <= (2+log 64)/64. e < 3 by its series.
    assert exp_lower(Q("4.16")) > 64
    legs = 6 * N * 3**40 * (Q("6.16") / 64)**49
    assert legs < Q(1, 10**22)
    return span, slope, upward, legs


def localization():
    # Both signs, all pairs of unit cells, and a common W for both scores.
    z = Q("7.8")
    for j in range(63, 258):
        assert (max(64, j-1) - Q(".000001"))**2 > (j+1)*z*z
    slopes = 8 * 770 * 195 * mills(z)
    # Lower bounds on 4(a v - N_y/(l^2 v_y))/(v + v_y).
    a = Q(".866")
    assert 4*a*a < 3
    assert Q(".992")**2 < 1 - Q(4 * 4**2, 64**2)
    for v, k in [(Q(".992"), Q("1.64")), (a, Q("1.50"))]:
        assert 4*(a*v-Q(".04")/v) > k*(1+v)
    assert Q("1.5") * 8 > Q("1.64") * 6
    delta, c = Q(1, 32), Q("1.64")
    r = 3 - 1/(2*c)
    n = (r-delta)//h
    assert n == 2727 and n*h + delta <= r
    s1, s2 = n*(n+1)//2, n*(n+1)*(2*n+1)//6
    b = c*(2*r*h*s1-h*h*s2) - n*Q(".000001")
    var = h*s2+n*n*delta
    z = Q("8.23")
    assert b > 0 and b*b > z*z*var
    displacement = 4 * (770/delta) * mills(z)
    return slopes, displacement


def check():
    bounds = guards() + localization()
    for name, value in zip(("span", "slope guard", "upward", "leg cap",
                            "all long slopes", "displacement"), bounds):
        print(name, f"{Decimal(value.numerator) / value.denominator:.8g}")
    # X and M lie in [0,8]. The range of the paired transform has length 16.32.
    debit = Q("16.32") * sum(bounds)
    print("localization debit", f"{float(debit):.8g}")
    assert debit < Q(".0000005")
    # The gradient comparison in the note gives these two variance bounds.
    c2, r, b = Q(64, 3), Q(3, 7), Q(1, 32)
    assert Q(".435")**2 < 4 * Q(".154") * Q(".31")
    for size in (Q(1, 8), r):
        assert (size-b)**2 < (size-r/4)/2

    def internal(scale):
        return 4*c2*Q(8, 3)*scale*(1-b/scale)**3

    coarse = 128/r + 2*c2 + internal(r)
    fixed = internal(Q(1, 2))
    v, w = [4*x*h/(Q("4.6")*256) for x in (coarse, fixed)]
    assert v == Q(19007725, 13674479616) and w == Q(1875, 6029312)
    for variance, allowance, target in [(v, Q(".00672"), Q("-.00245")),
                                        (w, Q(".00318"), Q("-.00599"))]:
        assert allowance > debit
        assert Q(".18")**2 * variance < (allowance-debit)**2
        assert target - allowance == Q("-.00917")
        print("variance", variance, "sufficient threshold", target)


if __name__ == "__main__":
    check()
