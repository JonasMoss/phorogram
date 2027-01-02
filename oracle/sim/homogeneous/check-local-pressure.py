"""Rational bounds for the exponential test for the upper cell graph."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, isqrt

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


def quadratic_margin(name, threshold, c, d, t, slope, offset, region="all"):
    """Use the tangent at t as an upper bound on log(w)."""
    assert c > 0 and slope > 0 and offset > 0
    quadratic = 6*c*d-threshold**2
    linear = 2*threshold*slope-12*c*d/t
    constant = 4*c*offset-slope**2-6*c*d-12*c*d*(log_hi(t)-1)
    # Split the radial variable at 1.1 if two different trials are used.
    cut = F("1.1")
    assert region in ("all", "left", "right")
    if region == "left":
        assert 0 < t <= cut
        coeff = 6*c*d/cut**2
        quadratic += coeff
        linear -= 2*coeff*t
        constant += coeff*t*t
    assert quadratic > 0
    if region == "right":
        assert 2*quadratic*cut+linear >= 0
        margin = constant+linear*cut+quadratic*cut**2
    else:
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


PI = F("3.141592653589793238")
# Density weights at 0, 1/2 and 1, then left and right endpoint
# scales in thousandths at 0 and 1. Each table has one row per cell.
SHORT = [
    (2050, 2460, 2643, 1000, 1127, 1549, 1487),
    (1349, 1206, 1035, 1118, 1179, 1569, 1505),
    (1012, 980, 892, 1165, 1218, 1583, 1518),
    (841, 843, 790, 1200, 1250, 1593, 1524),
    (724, 741, 709, 1229, 1279, 1594, 1523),
    (629, 657, 641, 1255, 1303, 1588, 1514),
    (547, 582, 579, 1276, 1325, 1573, 1495),
    (476, 516, 521, 1295, 1346, 1549, 1464),
    (414, 457, 470, 1313, 1364, 1511, 1419),
    (361, 407, 430, 1329, 1381, 1459, 1355),
    (317, 374, 416, 1344, 1397, 1386, 1258),
    (585, 503, 355, 1358, 1412, 1278, 1000)]
SHORT_TAIL = [1334, 1226, 1116, 1006, 897, 791, 690, 595, 507, 426, 354, 290, 234, 187, 147, 114, 87]

LONG = [
    (2501, 2665, 2758, 1000, 1036, 1396, 1367),
    (1373, 1164, 1004, 1032, 1048, 1409, 1378),
    (996, 923, 834, 1041, 1054, 1422, 1390),
    (811, 780, 723, 1045, 1057, 1432, 1398),
    (689, 676, 637, 1046, 1058, 1439, 1403),
    (596, 593, 567, 1045, 1057, 1440, 1403),
    (519, 522, 506, 1043, 1054, 1438, 1398),
    (453, 460, 451, 1040, 1050, 1431, 1388),
    (396, 404, 401, 1035, 1045, 1417, 1372),
    (345, 354, 357, 1029, 1039, 1398, 1347),
    (301, 310, 319, 1022, 1032, 1369, 1313),
    (263, 273, 288, 1014, 1024, 1331, 1265),
    (233, 247, 277, 1006, 1015, 1280, 1197),
    (441, 326, 256, 995, 1010, 1201, 1013)]
LONG_TAIL = [1112, 1049, 983, 914, 843, 771, 700, 629, 560, 494, 431, 372, 317, 268, 224, 184, 150]


def sqrt_hi(x):
    return sqrt_lo(x)+F(1, UNIT)


def norm_lower(m, b):
    # Mean norm of (sqrt(m^2+b^2) Z_1, sqrt(m^2+b^2) Z_2, b Z_3).
    v = m*m+b*b
    if not v:
        return F(0)
    z = m*m/v
    power = coeff = F(1)
    loss = F(0)
    remaining = 1-PI/4
    for j in range(1, 13):
        coeff *= F(abs(2*j-3), 2*j)
        power = up(power*z)
        loss += power*coeff/(2*j+1)
        remaining -= coeff/(2*j+1)
    assert remaining > 0 and z <= 1 and loss+power*z*remaining < 1
    return down(sqrt_lo(8*v/(PI+F(1, UNIT)))*(1-loss-power*z*remaining))


def side(L, a, b, t, e, s, bridge, eta):
    # Physical side length lies in [a, b] with mean t, measured in cells.
    v = sqrt_lo((t/L)**3)
    c, g = (scale*v for scale in bridge)
    assert e <= a <= t <= b <= e+1
    assert s > 0 and c >= 0 and 3*c*c <= s*s and 0 <= 3*g <= 1
    cost = s*s-1-2*log_lo(s)+c*c+F(3, 2)*(g-log_lo(1+g))
    low = s*sqrt_lo(PI/2)*(sqrt_lo(a)+sqrt_lo(b))/2
    high = s*sqrt_hi((PI+F(1, UNIT))*t/2)

    def coordinates(x, i):
        w = (x-i)/x
        f = i*w
        return (w*s*sqrt_lo(x)+c*f*sqrt_lo(3/x),
                sqrt_lo(f+3*g*f*f/x))

    total = F(0)
    for i in range(1, e+1):
        m, b0 = coordinates(a, i)
        n, b1 = coordinates(b, i)
        total += norm_lower((m+n)/2, (b0+b1)/2)
        # A supporting plane for the mean norm in (m, b, rho).
        if eta:
            m0, z = (m+n)/2, (b0+b1)/2
            if m0:
                den = sqrt_hi(z*z+F(6, 7)*m0*m0)
                small = sqrt_hi(z*z+F(3, 7)*m0*m0)
                diff = sqrt_lo(8/(PI+F(1, UNIT)))*m0**3/(15*den*small*(den+small))
                rho = ((a-i)/sqrt_hi(a)+(b-i)/sqrt_hi(b))/2
                total += down(eta*rho*diff)
    base = low/s
    gamma = sqrt_lo(F(1, 8))-F(1, 4)
    low += eta*gamma*low/s
    high += eta*(gamma+F(1, UNIT))*high/s
    return cost, low, high, total, s, eta, base


def window_trials(rows, bridge, eta1, eta2, N):
    trials = []
    L = len(rows)
    for e, (p0, pm, p1, s0, s1, r0, r1) in enumerate(rows):
        f = L-1-e

        def position(x):
            return x*x if not e else L-(1-x)**2 if not f else e+x

        for j in range(N):
            u = F(2*j+1, 2*N)
            mass = pm+(p0-pm)*max(0, 1-2*u)+(p1-pm)*max(0, 2*u-1)
            a, mid, b = (position(x) for x in (F(j, N), u, F(j+1, N)))
            t = (a+4*mid+b)/6
            dy = (L-t)/4 if not e else t/4 if not f else t*(L-t)
            left = side(L, a, b, t, e, (s0+(s1-s0)*u)/1000, bridge, eta1*sqrt_lo(t/L))
            right = side(L, L-b, L-a, L-t, f, (r0+(r1-r0)*u)/1000, bridge, eta2)
            trials.append((mass, e, t, dy, left, right))
    total = sum(x[0] for x in trials)
    return [(mass/total, *rest) for mass, *rest in trials]


def endpoint_moments():
    """Check the moments in the radial change of variables."""
    def moment(j, radial=False, energy=False):
        # X has unit exponential law. Integrate X^n exp(-i X).
        return sum(comb(j, i)*F(-1, 4)**(j-i)*comb(i, r)*(-2)**r
                   * F(factorial(r+energy), (i+1)**(r+energy+1))
                   for i in range(j+1) for r in range(i+1 if radial else 1))

    # The minimum of (1-2X)exp(-X) occurs at X = 3/2.
    assert sum(F(3, 2)**j/factorial(j) for j in range(6)) > F(40, 9)
    assert moment(1, energy=True) == 0 and moment(2, energy=True) == F(7, 144)
    assert [moment(j)+moment(j, radial=True) for j in range(1, 5)] == [
        0, F(85, 216), -F(1, 72), F(497473, 3600000)]


def extra(side, lam=F(0), avg=F(16), moments=(F(0),)*3):
    """Additional entropy of the planar endpoint map."""
    _, _, _, _, s, eta, _ = side
    lower = s-lam*(avg-16)-F(7, 10)*eta
    assert s >= lower > 0 and lam >= 0 and eta >= 0
    u2, u3, u4 = (lam**j*m for j, m in enumerate(moments, 2))
    b2 = F(85, 216)*eta**2
    b4 = F(497473, 3600000)*eta**4
    return up(u2+F(7, 144)*eta**2+(2*u2+b2)/(2*s*s)
              -(2*u3-eta**3/72)/(3*s**3)
              +(2*u4+6*u2*b2+b4)/(4*s**3*lower))


def refined_windows(rows, terminal, mu, bridge, rate, eta1, eta2, kappa, N, theta, goals, spans=()):
    L = len(rows)
    draws = window_trials(rows, bridge, eta1, eta2, N)
    tail = [F(w, sum(terminal)) for w in terminal]
    cuts = [sum(x[0] for x in draws if x[1] == i) for i in range(L)]
    assert sum(cuts) == sum(tail) == 1 and len(tail) == len(DURATIONS)
    assert min(x[0] for x in draws) > 0 and min(tail) > 0 and 1 < L <= 16
    p, q = sum((16+i)*w for i, w in enumerate(cuts)), sum((16+i)*w for i, w in enumerate(tail))
    assert 0 <= kappa <= 2 and mu >= 0 and rate >= 0
    half = F(L-1, 2)
    v = sum((i-half)**2 for i in range(L))
    moments = [[sum((16+j-mean)**r*w for j, w in enumerate(law)) for r in (2, 3, 4)]
               for mean, law in ((p, cuts), (q, tail))]
    cost = F(0)
    extra_cost = [F(0), F(0)]
    square = [F(0), F(0)]
    score = [F(0), F(0)]
    start = [F(1)]
    for mass, e, t, dy, left, right in draws:
        # Lower and upper bounds for the endpoint means are d,D and y,Y.
        a, d, D, left_sum, _, _, _ = left
        b, y, Y, right_sum, _, _, base = right
        lam = rate*sqrt_lo((L-t)/L)
        f = L-1-e
        cost += mass*(log_hi(up(N*mass*(PI+F(1, UNIT))*sqrt_hi(dy)))+a+b
                      +mu*(D-y+L*mu/2)+extra(left))

        # J, I and the right endpoint entropy depend on the successor
        # law. All windows but the last have a window as successor.
        for i, mean in enumerate((p, q)):
            shift = kappa*half
            slope = mean-2*f+shift
            gain = ((16-e+shift)*d+slope*(y if slope >= 0 else Y)
                    +(2-kappa)*(left_sum+right_sum)
                    +mu*((16+e)*t-e*(e+1)-mean*(L-t)+f*(f+1)))
            extra_cost[i] += mass*extra(right, lam, mean, moments[i])
            score[i] += mass*down(gain+moments[i][0]*lam*base)
            tilt = (16+e+mean)*((e-half)*t-F(e*(e+1), 2))
            square[i] += mass*kappa*(tilt+2*v-kappa*v/2)
    assert min(score) > 0 and cost > 0

    def gap(left, right):
        """Half the variance over the uncovered continuation cells of one bin."""
        result = F(0)
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                first = L-i if left is cuts else 1
                last = 16 if right is cuts else 16+j
                assert 1 <= first <= last <= 16+j
                result += x*y*sum((16+j-2*a)**2 for a in range(first, last))
        return result*H**3/2

    @cache
    def g(theta, upper, following_window):
        # One uncovered starting cut. Add a second cut in the matrix test.
        c = coefficients(H**3*theta**2, upper)
        result = F(0)
        for i, x in enumerate(tail):
            for j, y in enumerate(cuts if following_window else tail):
                m = moment(c, 16+i, 16+j)
                result += x*y*(log_hi(up(m)) if upper else log_lo(down(m)))
        return result

    delta = F(".00001")
    for free, targets in ((2, goals), (1, spans)):
        if not targets:
            continue

        def moment_sum(value, upper=False):
            return g(value, upper, True)+(g(value, upper, False) if free == 2 else 0)

        mid = moment_sum(theta)
        slope = (mid-moment_sum(theta-delta, True))/delta
        intercept = mid-theta*(moment_sum(theta+delta, True)-mid)/delta
        first = gap(start, cuts)+gap(cuts, tail)+(free-1)*gap(start, tail)
        inner = gap(cuts, cuts)
        for k, z, t, *region in targets:
            n = k-free
            assert n >= 1
            t, z = F(t), F(z)
            a = (slope+sqrt_lo(H**3)*((n-1)*score[0]+score[1]))/k
            b = (free*entropy(tail)-n*cost+intercept-(n-1)*extra_cost[0]-extra_cost[1])/k
            d = (n*p+free*q)/k
            c = (first+(n-1)*inner+H**3*((n-1)*square[0]+square[1]))/k
            A = sum(mult*sum(x*cubic(16+i) for i, x in enumerate(law))
                    for mult, law in [(n, cuts), (free, tail)])/k
            B = z*d*H+A
            label = "Refined windows" if free == 2 else "Scalar span"
            if region:
                label += " "+region[0]
            quadratic_margin(f"{label} {k}", B, c, d, t, a, b, *region)


def adaptive_test():
    endpoint_moments()
    refined_windows(SHORT, SHORT_TAIL, F(".157"), (F(".199"), F(".1077")),
                    F(".042"), F(".375"), F(".52"), F(".81"), 12, F(".69"),
                    [(3, "1.31", "1.049"), (4, "1.24", "1.043"),
                     (5, "1.19", "1.039"), (6, "1.15", "1.034"),
                     (7, "1.123", "1.030"), (8, "1.09", "1.025"),
                     (9, "1.06", "1.020")],
                    [(2, "1.24", "1.0443"), (3, "1.15", "1.035"),
                     (4, "1.09", "1.026")])
    middle = [row[:3]+tuple(1000+F(7, 10)*(s-1000) for s in row[3:]) for row in SHORT]
    refined_windows(middle, SHORT_TAIL, F(".155"), (F(".145"), F(".08")),
                    F(".032"), F(".15"), F(".39"), F(".9"), 12, F(".55"),
                    [(10, "1.03", "1.032"), (11, "1.02", "1.029"),
                     (12, "1.00", "1.027"), (13, ".99", "1.025"),
                     (14, ".98", "1.023"), (15, ".97", "1.020"),
                     (16, ".96", "1.017"), (17, ".95", "1.014"),
                     (18, ".93", "1.011")],
                    [(5, "1.03", "1.032"), (6, "1.00", "1.028"),
                     (7, ".992", "1.0231", "right"), (8, ".965", "1.018"),
                     (9, ".938", "1.011")])
    refined_windows(LONG, LONG_TAIL, F(".2008"), (F(".1084"), F(".0667")),
                    F(".0219"), F(".0193"), F(".3915"), F(".91"), 12, F(".36"),
                    [(19, ".916", "1.031"), (20, ".913", "1.030"),
                     (21, ".909", "1.029"), (22, ".906", "1.028"),
                     (23, ".903", "1.027"), (24, ".900", "1.026"),
                     (25, ".897", "1.025"), (26, ".894", "1.024"),
                     (27, ".891", "1.022"), (28, ".888", "1.021"),
                     (29, ".885", "1.020"), (30, ".882", "1.018"),
                     (31, ".879", "1.017"), (32, ".876", "1.015"),
                     (33, ".8727", "1.013")],
                    [(10, ".912", "1.031"), (11, ".905", "1.029"),
                     (12, ".899", "1.027"), (13, ".894", "1.024"),
                     (14, ".888", "1.022"), (15, ".883", "1.019"),
                     (16, ".877", "1.016"), (17, ".87205", "1.012", "right")])
    seven = [tuple((625+i)*x for x in row[:3])+
             tuple(1000+F(".776")*(x-1000) for x in row[3:])
             for i, row in enumerate(SHORT)]
    tail = [F("1.0276")**i*x for i, x in enumerate(SHORT_TAIL)]
    refined_windows(seven, tail, F(".14146"), (F(".1075"), F(".06854")),
                    F(".03106"), F(".21409"), F(".42275"), F("1.07155"), 12, F(".518"),
                    [], [(7, ".992", "1.0209", "left")])
    # Modify the long window slightly for a single free terminal duration.
    last = [tuple((500+i)*x for x in row[:3])+
            tuple(1000+F("1.048")*(x-1000) for x in row[3:])
            for i, row in enumerate(LONG)]
    tail = [(10000+27*i)*x for i, x in enumerate(LONG_TAIL)]
    refined_windows(last, tail, F(".20467"), (F(".09954"), F(".06296")),
                    F(".02248"), F(".02439"), F(".4003"), F("1.1246"), 24, F(".335"),
                    [], [(17, ".87205", "1.01284", "left")])


def survival_pilot():
    # Arithmetic only. Counts come from the simulation in local-survival.cpp.
    n = 16384
    def numerator(q, failures):
        return sum(comb(n,j)*q**j*(5000-q)**(n-j) for j in range(failures+1))

    # Binomial lower tails at q = 0.002 and 0.0066. Allow both thresholds
    # at all four marker ranges and all nine block widths.
    assert 36*10**12*(numerator(10,0)+numerator(33,39)) < 5000**n
    t = F(7,25)
    assert 32**32 < F("84.45")**25
    for w,r,a,k,q,gap in [
        (352, 96,3, 71,".0066",".00445"),
        (416,416,2, 77,".002", ".01526"),
        (416,416,3,103,".002", ".000683"),
    ]:
        assert 32 <= r <= w and a*w+r <= 16*(k+1)
        # Bound log(1+x) by x in the skipped-block estimate.
        assert 684*H*F("83.45")*F(q)**a < t*w*F(gap)**2
    assert F(".867190")+F(".00445") < F(".872")


def finite_scores():
    # Check only the constants in the difference and terminal strip bounds.
    length = 64*H
    assert length == F("7.6")
    assert 3*H < F(".6")**2 and H*F("3.8")**2/6 < F(".287")
    assert 2*F("3.8")*160*F(".6")+158*F(".287") < 775
    assert F("6.624")+775*F(".002")**2 < length*F(".872")

    for a,b in [(111,47),(47,111)]:
        assert F("1.175")*a*H+F(".287")*b < 40
    assert H**3*(342*111+1024) < F("8.1")**2
    assert H**3*(342*47+1024) < F("5.4")**2

    def exp_lower(x):
        return sum(x**j/factorial(j) for j in range(70))

    gap = 16*length-40
    assert 32*14**2*10**6 < gap*length*exp_lower(gap**2/(2*14**2))
    assert F(".04")*(16+F(".835001")) < 1
    assert 2*10**12 < exp_lower(F(29))
    assert F("1.701864")-F(".850")-H**2/6 > F(".84951")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    survival_pilot()
    finite_scores()
    upper_test()
    lower_test()
    tuple_ceiling()
    adaptive_test()
    print("Pressure matrix checks passed")
