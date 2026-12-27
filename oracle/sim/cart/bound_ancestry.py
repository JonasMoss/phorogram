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
    legs = 2*N*face_bound(12, 12) + 4*N*face_bound(16, 40)
    assert legs < Q(4, 10**10)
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


def face_bound(n, cutoff):
    # b_1 = 1, b_2 = sqrt(pi/2) < 1.254, b_{j+2} = b_j/j.
    assert Q(11, 7) < Q("1.254")**2
    b = Q(1) if n % 2 else Q("1.254")
    for j in range(1 if n % 2 else 2, n, 2):
        b /= j
    return b * Q(cutoff, 32)**(n-1) / factorial(n-1)


def obstruction():
    r = 127*h
    start = 1612*r + h/2
    assert 1 < start < 257 and 513 < start + 3*127 < 769
    assert 1024*r == 127 and r < Q(1, 8)
    assert Q(".2") < Q(".0002")*2/h-Q(".17")
    assert Q(".0002")*2/h+Q(".17") < Q(".6")
    assert Q(".17")-64*Q(".00001") > Q(".169")
    floor = Q(".169")**2*(1-1/(16*r)-Q(1, 128))
    assert floor > Q(".0139")
    assert Q("3.464")**2 < 12
    assert (3*Q("3.464")/16+Q(".75"))*(4*r)**2 > Q(".34")
    assert 2*r*Q(".17")+Q(".1")+Q(".0005") < Q(".15")
    assert Q(".55")*(1+Q(".85")) > 1 and Q(".85")**2 < 1-Q(".51")**2
    # Reflection and the cap estimate. Round each summand up separately.
    def tail(b, duration):
        return 50 / exp_lower(2*(Q(".96")*b)**2/duration)

    failure = 2*N*(tail(Q(".1"), h/2)+tail(Q(".01"), h/1000))
    assert failure < Q(".000001")
    price = Q(0)
    for i in range(-64, 65):
        u = (abs(i)+Q(".51"))*h
        assert u < Q(".51")*r
        b = Q("3.464")*(2*r*r-Q("1.55")*u*u)-Q(".17")*(r+(i+1)*h)-Q(".0005")
        assert b > Q(".05")
        price += -((-2*tail(b, h/2)) // Q(1, 10**10)) * Q(1, 10**10)
    assert price < Q(".01")
    bad = Q(".000002")
    diff = Q(".00001") + Q(".01")/4 + 8*bad - (1-bad)*Q(".0139")
    assert diff < Q("-.0113") and Q("1.2")*diff < Q("-.0135")
    assert Q(".17")*h+2*Q(".00001") < Q(".0002")
    assert 2*Q(".0002")*32*Q(".4") < Q(".006")
    print("adverse shapes: mesh floor", float(floor), "node failure bound", float(price))


def check():
    obstruction()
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
