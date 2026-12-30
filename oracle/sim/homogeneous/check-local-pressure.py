"""Rational bounds for the exponential test for the upper cell graph."""
from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt

H = F(19, 160)
DURATIONS = range(16, 33)
UNIT = 10**18


def down(x):
    return F((x*UNIT).__floor__(), UNIT)


def up(x):
    return -down(-x)


def sqrt_lo(x):
    return F(isqrt((x*UNIT**2).__floor__()), UNIT)


def log_part(x):
    """Lower bound on log(x) for 1 <= x <= 2, with error below 10^-20."""
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    # Remainder <= 2*(1/3)^45/(45*(1-1/9)).
    return 2*sum(t**j/j for j in range(1, 45, 2))


LOG_TWO = log_part(F(2))


@cache
def log_lo(x):
    exponent = 0
    while x >= 2:
        exponent += 1
        x /= 2
    while x < 1:
        exponent -= 1
        x *= 2
    assert abs(exponent) < 50
    return down(exponent*LOG_TWO + log_part(x) - F(1, UNIT))


def log_hi(x):
    return log_lo(x) + F(3, UNIT)


def coefficients(scale_squared, upper):
    # c_k = E|Z|^k * scale^k/k! for Z standard normal.
    pi = F("3.141592653589793238") if upper else F("3.141592653589793239")
    first = sqrt_lo(2*scale_squared/pi) + F(int(upper), UNIT)
    c = [F(1), first]
    for k in range(36):
        c.append(c[k]*scale_squared/(k+2))
    assert 32**2*scale_squared <= F(9, 4)
    if upper:
        # For k>=36 the ratio two terms apart, including the homogeneous
        # polynomial, is <= (9/4)*(k+3)/((k+1)*(k+2)) < 1/10.
        c[-1] *= F(10, 9)
        c[-2] *= F(10, 9)
    return c


@cache
def powers(p, q):
    return [sum(p**i*q**(k-i) for i in range(k+1)) for k in range(38)]


def moment(c, p, q):
    return sum(a*b for a, b in zip(c, powers(p, q)))


def cubic(q):
    return (q*H)**3/6


def variance_half(q):
    return H**3*q*(q-1)*(q-2)/6


def upper_test():
    beta, v, target = F("1.07"), F("1.11"), F("1.469")
    vector = [1000000, 1039357, 1081182, 1125673, 1173046, 1223539,
              1277412, 1334950, 1396469, 1462312, 1532862, 1608537,
              1689801, 1777164, 1871194, 1972517, 2081827]
    c = coefficients(H**3*beta**2/v, True)
    weights = []
    for q in DURATIONS:
        t = (beta*(target*q*H+cubic(q))-beta**2*variance_half(q)/v
             - F(3, 2)*q*(v-1-log_lo(v)))
        assert t > 0
        weights.append(up(1/sum(t**i/factorial(i) for i in range(41))))
    ratios = []
    for p, y in zip(DURATIONS, vector):
        ratios.append(sum(up(moment(c, p, q))*w*z
                          for q, w, z in zip(DURATIONS, weights, vector))/y)
    assert len(ratios) == len(DURATIONS) == len(weights)
    assert max(ratios) < 1
    print("Upper row ratio in millionths at most", (max(ratios)*10**6).__ceil__())


def lower_test():
    frequencies = [1454727, 1267627, 1103350, 959265, 833029, 722554,
                   625983, 541663, 468129, 404077, 348352, 299934,
                   257915, 221498, 189975, 162724, 139198]
    law = [F(i, sum(frequencies)) for i in frequencies]
    assert len(law) == len(DURATIONS)

    def mean(f):
        return sum(p*f(q) for p, q in zip(law, DURATIONS))

    def g(theta, upper):
        c = coefficients(H**3*theta**2, upper)

        def entry(i, j):
            x = moment(c, i, j)
            return log_hi(up(x)) if upper else log_lo(down(x))

        return mean(lambda i: mean(lambda j: entry(i, j)))

    theta, step = F("1.015"), F("0.00001")
    mid = g(theta, False)
    slope = (mid-g(theta-step, True))/step
    intercept = mid-theta*(g(theta+step, True)-mid)/step
    entropy = -sum(p*log_hi(p) for p in law)
    a, c, d = mean(cubic), mean(variance_half), mean(lambda q: q)
    # The block label is the sum of the first k-1 durations and
    # the final duration. A shift of the support leaves entropy unchanged.
    totals = [F(1)]
    for k, bound in enumerate(["1.468", "1.468", "1.179", ".971"], 1):
        combined = (entropy-sum(p*log_hi(p) for p in totals))/k
        threshold = F(bound)*d*H+a
        assert slope > 0 and combined+intercept > 0
        # Bound log(w) by its tangent at t in the squared inequality.
        t = F(["1.054", "1.054", "1.04", "1.032"][k-1])
        quadratic = 6*c*d-threshold**2
        linear = 2*threshold*slope-12*c*d/t
        constant = 4*c*(combined+intercept)-slope**2-6*c*d-12*c*d*(log_hi(t)-1)
        assert quadratic > 0
        margin = constant-linear**2/(4*quadratic)
        assert margin > 0
        print("Block", k, "quadratic margin in millionths at least", (margin*10**6).__floor__())
        new = [F(0)]*(len(totals)+len(law)-1)
        for i, p in enumerate(totals):
            for j, q in enumerate(law):
                new[i+j] += p*q
        totals = new


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    upper_test()
    lower_test()
    print("Pressure matrix checks passed")
