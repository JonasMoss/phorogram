"""Rational bounds for the exponential test for the upper cell graph."""
from fractions import Fraction as F
from functools import cache
from itertools import product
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


def entropy(law):
    assert sum(law) == 1 and min(law) > 0
    return -sum(p*log_hi(p) for p in law)


def geometric(n, ratio):
    weights = [ratio**i for i in range(n)]
    return [x/sum(weights) for x in weights]


def trials():
    frequencies = [1454727, 1267627, 1103350, 959265, 833029, 722554,
                   625983, 541663, 468129, 404077, 348352, 299934,
                   257915, 221498, 189975, 162724, 139198]
    law = [F(i, sum(frequencies)) for i in frequencies]
    assert len(law) == len(DURATIONS)
    # Independent durations. Track the sum of the first k-1 by convolution.
    pairs = {(p, q): law[p-16]*law[q-16] for p in DURATIONS for q in DURATIONS}
    totals = [F(1)]
    for k in range(1, 5):
        yield pairs, (entropy(law)+entropy(totals))/k
        new = [F(0)]*(len(totals)+len(law)-1)
        for i, p in enumerate(totals):
            for j, q in enumerate(law):
                new[i+j] += p*q
        totals = new

    # Independent labels. Balance the first k-1 durations at their given sum.
    for k in (5, 6):
        n = k-1
        spans = geometric(16*n+1, F(".90"))
        ends = geometric(17, F(".88"))
        pairs = {(p, q): F(0) for p in DURATIONS for q in DURATIONS}
        for span, mass in enumerate(spans, 16*n):
            a, b = divmod(span, n)
            path = [a]*(n-b)+[a+1]*b
            assert sum(path) == span and len(path) == n
            for q, prob in zip(DURATIONS, ends):
                pairs[q, path[0]] += mass*prob/k
                pairs[path[-1], q] += mass*prob/k
            for p, q in zip(path, path[1:]):
                pairs[p, q] += mass/k
        yield pairs, (entropy(spans)+entropy(ends))/k


def seven():
    """Average the log products over simultaneous two-site shifts."""
    spans = geometric(61, F(".92"))
    ends = geometric(17, F(".88"))
    pairs = {(p, q): F(0) for p in DURATIONS for q in DURATIONS}
    gain = F(0)
    for spare, mass in enumerate(spans):
        r = min(spare//2, 5)
        gain += mass*r*F(".39")/7
        x, y = divmod(spare-2*r, 6)
        base = [16+x+int(i >= 6-y)+2*int(i >= 6-r) for i in range(6)]
        counts = {p: 0 for p in pairs}
        for bits in product((0, 2), repeat=r):
            e = [0]*(6-r)+list(bits)+[0]
            path = [b+right-left for b, left, right in zip(base, e, e[1:])]
            assert len(path) == 6 and sum(path) == 96+spare and min(path) >= 16 and max(path) <= 32
            for i in range(6-r, 6):
                assert path[i-1 if e[i] else i] >= 18
            for p, q in zip(path, path[1:]):
                counts[p, q] += 1
            for q, prob in zip(DURATIONS, ends):
                counts[q, path[0]] += prob
                counts[path[-1], q] += prob
        for pair, count in counts.items():
            pairs[pair] += mass*count/(7*2**r)
    x = F(".65")
    assert 16**2*H**3 > x**2
    assert F(".398")**2 * 2 * F("3.14160") < 1
    assert log_lo(1+F(".796")*(x-x**3/6)) > F(".39")
    return pairs, (entropy(spans)+entropy(ends))/7, gain


def tuple_ceiling():
    """Limits of following only a few fixed tuples in a group."""
    for beta, v, target in [(F(".7505"), F("1.0485"), F(".808")),
                            (F(".801"), F("1.054"), F(".872"))]:
        scale = H**3*beta**2/v
        c = coefficients(scale, True)
        denom = moment(coefficients(scale, False), 16, 16)
        b = []
        for q in DURATIONS:
            cost = (beta*(target*q*H+cubic(q))-beta**2*variance_half(q)/v
                    - F(3, 2)*q*(v-1-log_lo(v)))
            assert cost > 0
            b.append(up(moment(c, 16, q)**2 /
                        (denom*sum(cost**i/factorial(i) for i in range(41)))))
        assert b[0] > b[1] > 0 and all(y*y > x*z > 0 for x, y, z in zip(b, b[1:], b[2:]))

        def row(n):
            total = sum(x**(n-i)*y**i for x, y in zip(b, b[1:]) for i in range(n))
            return (total+b[-1]**n)*sum(b)

        print("One tuple at", target, "seven-bin ratio in millionths at most",
              (row(6)*10**6).__ceil__())
        if target == F(".808"):
            assert row(6) < 1 and row(6) < row(5)
        else:
            assert row(5) < F(".992")
            assert row(6) < F(".476")*row(5)
            print("Six-bin ratio in millionths at most", (row(5)*10**6).__ceil__())


def quadratic_margin(name, threshold, c, d, t, slope, offset):
    """Use the tangent at t as an upper bound on log(w)."""
    assert c > 0 and slope > 0 and offset > 0
    quadratic = 6*c*d-threshold**2
    linear = 2*threshold*slope-12*c*d/t
    constant = 4*c*offset-slope**2-6*c*d-12*c*d*(log_hi(t)-1)
    assert quadratic > 0
    margin = constant-linear**2/(4*quadratic)
    assert margin > 0
    print(name, "quadratic margin in millionths at least", (margin*10**6).__floor__())


def lower_test():
    bounds = ["1.468", "1.468", "1.179", ".971", ".949", ".869"]
    points = ["1.015"]*4+[".81", ".77"]
    tangents = ["1.054", "1.054", "1.04", "1.032", "1.030", "1.027"]
    step = F("0.00001")

    @cache
    def entry(theta, upper, p, q):
        c = coefficients(H**3*theta**2, upper)
        x = moment(c, p, q)
        return log_hi(up(x)) if upper else log_lo(down(x))

    def test(name, pairs, combined, target, theta, t, gain=0):
        assert sum(pairs.values()) == 1 and min(pairs.values()) >= 0

        def mean(f):
            return sum(prob*f(q) for (p, q), prob in pairs.items())

        def g(theta, upper):
            return sum(prob*entry(theta, upper, min(p, q), max(p, q))
                       for (p, q), prob in pairs.items() if prob)

        a, c, d = mean(cubic), mean(variance_half), mean(lambda q: q)
        mid = g(theta, False)
        slope = (mid-g(theta-step, True))/step
        intercept = mid-theta*(g(theta+step, True)-mid)/step
        threshold = target*d*H+a
        quadratic_margin(name, threshold, c, d, t, slope+gain, combined+intercept)
        if gain:
            quadratic_margin(name, threshold, c, d, t, slope, combined+intercept+gain)

    for k, (pairs, combined) in enumerate(trials(), 1):
        test(f"Block {k}", pairs, combined, F(bounds[k-1]), F(points[k-1]), F(tangents[k-1]))
    # For residues 2 and 3, two adjacent lengths can be swapped
    # between neighbours of lengths a and a+1. Use the log gain
    # (1/5) min(theta, 1) from the sign of the earlier split cell.
    assert k == 6
    weights = [F(".90")**i for i in range(81)]
    gain = sum(x for i, x in enumerate(weights) if i % 5 in (2, 3))/sum(weights)/30
    assert 15**2*H**3 > F(".61")**2
    delta = F(".398")*(F(".61")-F(".61")**3/6)
    assert F(".398")**2 * 2 * F("3.14160") < 1
    assert delta-delta**2/2 > F(".20")
    test("Swap", pairs, combined, F(".872"), F(".77"), F("1.027"), gain)
    pairs, combined, gain = seven()
    test("Shifts", pairs, combined, F(".880"), F(".72"), F("1.025"), gain)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    upper_test()
    lower_test()
    tuple_ceiling()
    print("Pressure matrix checks passed")
