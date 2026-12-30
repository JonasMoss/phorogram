"""Integer enclosures for the squared-norm bound on grouped Brownian scores."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import exp, isqrt, sqrt

S = 10**95
H = F(19, 160)
M = 16
STEPS = range(M, 2*M+1)
BITS = range(2)


def floor(t):
    return (t*S).__floor__()


def ceil(t):
    return -floor(-t)


def atan(x):
    # Alternating series at x in (0,1).
    a = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(80))
    return a, a+x**161/161


def pi_bounds():
    a, b = atan(F(1, 5))
    c, d = atan(F(1, 239))
    return 16*a-4*d, 16*b-4*c


def log_bounds(v):
    t = (v-1)/(v+1)
    assert 0 < t < 1
    a = 2*sum(t**j/j for j in range(1, 161, 2))
    return a, a+2*t**161/(161*(1-t*t))


def exp_negative(low, high):
    """Enclose exp(-x) with x and result scaled by S."""
    assert 0 <= low <= high <= 16*S
    # Exp(x/16) by Horner. Bound the discarded tail in the innermost
    # expression by a geometric series of ratio 1/201.
    a, b = S, 2*S
    for j in range(200, 0, -1):
        a, b = S+low*a//(16*S*j), S-((-high*b)//(16*S*j))
    for _ in range(4):
        a, b = a*a//S, -((-b*b)//S)
    return S*S//b, -((-S*S)//a)


def cut_moments(scale2):
    """Enclose E exp(sqrt(scale2) (pD+qY)/2) for unit cell extrema."""
    r = scale2*32**2
    assert 0 < r <= 2
    pi_lo, pi_hi = pi_bounds()
    coefficients = [(S, S), (isqrt(floor(2*r*S/pi_hi)), isqrt(floor(2*r*S/pi_lo))+1)]
    for j in range(2, 202):
        a, b = coefficients[-2]
        coefficients.append((int(a*r/j), -((-b*r/j).__floor__())))
    # Absolute ratio two terms apart after order 200 is < 1/2,
    # including the homogeneous polynomial bound j+1.
    tail = 2*sum((j+1)*coefficients[j][1] for j in (200, 201))

    @cache
    def moment(p, q):
        assert max(abs(p), abs(q)) <= 64
        poly, power, lo, hi = 0, 1, -tail, tail
        for j, (a, b) in enumerate(coefficients[:200]):
            poly = poly*p+power
            power *= q
            if poly < 0:
                a, b = b, a
            lo += (poly*a) >> (6*j)
            hi -= (-poly*b) >> (6*j)
        assert 0 < lo <= hi
        return lo, hi

    return moment


def times(x, y):
    """Product of two nonnegative intervals, in units of 1/S."""
    assert x[0] >= 0 and y[0] >= 0
    return x[0]*y[0]//S, -((-x[1]*y[1])//S)


def multiply(x, y):
    """Multiply signed intervals in units of 1/S."""
    products = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(products)//S, -((-max(products))//S)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(x, n, d=1):
    assert d > 0
    a, b = sorted((x[0]*n, x[1]*n))
    return a//d, -((-b)//d)


def ratio(a, b):
    assert a[0] > 0 and b[0] > 0
    return a[0]*S//b[1], -((-a[1]*S)//b[0])


def cut_probabilities(scale2):
    """Conditional distribution of the binned rise under a cell tilt."""
    pi_lo, pi_hi = pi_bounds()
    density = isqrt(floor(S/(2*pi_hi))), isqrt(floor(S/(2*pi_lo)))+1
    t = isqrt(floor(scale2*S))
    parameter = t, t+1

    @cache
    def gaussian(p, j):
        # Half-line Gaussian integral at p*c/2 - j/4.
        arg = plus(scale(parameter, p, 2), (-j*S//4,)*2)
        square = multiply(arg, arg)
        assert square[1] <= 20*S
        a, b = (S//2, S//2), multiply(arg, density)
        value = plus(a, b)
        for i in range(1, 151):
            a = scale(multiply(a, square), 1, 2*i)
            b = scale(multiply(b, square), 1, 2*i+1)
            value = plus(value, plus(a, b))
        # From orders 300 and 301 the absolute ratios two terms apart
        # are below 1/2. Include one extra copy of both absolute bounds.
        tail = max(map(abs, a))+max(map(abs, b))
        return plus(value, (-tail, tail))

    @cache
    def exponential(q, j):
        # exp(q*c*j/8 - j*j/32)
        t = plus(scale(parameter, -q*j, 8), (j*j*S//32,)*2)
        if t[0] >= 0:
            return exp_negative(*t)
        assert t[1] <= 0
        return ratio((S, S), exp_negative(-t[1], -t[0]))

    def tail(p, q, j):
        x, y = gaussian(p, j), gaussian(q, j)
        if p == q:
            # Limit of the divided difference at identical coefficients.
            arg = scale(parameter, p, 2)
            slope = plus(multiply(plus(arg, (-j*S//4,)*2), x), density)
            divided = plus(x, multiply(arg, slope))
        else:
            num = plus(scale(y, q), scale(x, -p))
            divided = scale(num, 1 if q > p else -1, abs(q-p))
        return times(scale(divided, 2), exponential(q, j))

    @cache
    def probabilities(p, q):
        masses = [tail(p, q, j) for j in range(12)]+[(0, 0)]
        probs = [ratio(plus(a, scale(b, -1)), masses[0])
                 for a, b in zip(masses, masses[1:])]
        assert sum(a for a, _ in probs) <= S <= sum(b for _, b in probs)
        return probs

    return probabilities


def local_filter(scale2, tune):
    """Integrate the product of the two coefficients given the pair tilt."""
    probabilities = cut_probabilities(scale2)

    @cache
    def parameters(u, w):
        # Floating point only picks rational witnesses. The proof works
        # for every possible choice passing the range check.
        m, s, a, b = tune
        values = []
        for diff in range(-11, 12):
            d = s*(1+a*(u+w-40))*(diff/4+b*(u-w-1))
            r = exp(-sqrt(m*m+d*d))
            t = F(round(1000*r/(1+sqrt(1-r*r))), 1000)
            assert 0 <= t < 1
            values.append(t)
        return tuple(values)

    @cache
    def choice(u, w, x):
        if u == M or w == 2*M:
            assert x == 0
            return (F(1),)*23
        return tuple((2*t if x else 1+t*t)/(1-t*t) for t in parameters(u, w))

    @cache
    def weights(u, w, z, x, y):
        return [(floor(a*b), ceil(a*b)) for a, b in zip(choice(u, w, x), choice(u, z, y))]

    def factor(u, v, x, y, X, Y, left, right):
        # On the current cell bin the drop instead of the rise, by symmetry.
        before, after = probabilities(*left), probabilities(*right[::-1])
        coeff = weights(u, v-X, v-Y, x, y)
        low = high = 0
        for j, (a, b) in enumerate(before):
            for i, (c, d) in enumerate(after):
                lo, hi = coeff[11+j-i]
                low += a*c*lo
                high += b*d*hi
        return low//(S*S), -((-high)//(S*S))

    return factor


def transitions(beta, v, z, tune):
    """Sparse start, internal and final transitions for the two paths."""
    scale2 = beta**2*H**3/v
    moment = cut_moments(scale2)
    log_lo, log_hi = log_bounds(v)

    @cache
    def base(a, b, variance4):
        # Negative log after averaging two paths and integrating continuations.
        half = F(a+b, 2)
        cost = beta*(z*H*half+H**3*(a**3+b**3)/12)-scale2*variance4/8
        rad = F(3, 2)*half
        return exp_negative(floor(cost-rad*(v-1-log_lo)),
                            ceil(cost-rad*(v-1-log_hi)))

    def cell(index, p, a):
        if index == 0:
            return p, a
        assert -1 <= index < a
        c = a-2*index if index > 0 else -p-2*index
        return -c, c

    def integral(p, q, a, b, x, y, width, X, Y):
        # The anchor cut is at 0. The two actual cuts are at -x and -y.
        # Stop just before the earlier of the next two cuts.
        cuts, variance4 = (S, S), 0
        for j in range(-max(x, y), width-max(X, Y)):
            l, r = cell(j+x, p, a)
            ll, rr = cell(j+y, q, b)
            if j == -x or j == -y:
                cuts = times(cuts, moment(l+ll, r+rr))
            else:
                assert l+ll == -r-rr
                variance4 += (r+rr)**2
        return times(cuts, base(a, b, variance4))

    local = local_filter(scale2, tune)

    def both(j, x, y, p, q, a, b):
        l, r = cell(j+x, p, a)
        ll, rr = cell(j+y, q, b)
        return l+ll, r+rr

    # A state consists of the anchor duration and the left, then right
    # endpoint offsets of both paths. Each gap must be valid at all
    # three stages of expansion from right to left.
    states = [(u, e, f, x, y) for u in STEPS for e, f, x, y in product(BITS, repeat=4)
              if M <= u-x <= u-x+e <= 2*M and M <= u-y <= u-y+f <= 2*M]
    index = {state: i for i, state in enumerate(states)}
    boundary = [index[u, 0, 0, 0, 0] for u in STEPS]
    start, middle, end = [[] for _ in STEPS], [[] for _ in states], [[] for _ in states]
    for i, (u, e, f, x, y) in enumerate(states):
        p, q = u-x+e, u-y+f
        for width, X, Y in product(STEPS, BITS, BITS):
            j = index.get((width, x, y, X, Y))
            if j is None:
                continue
            a, b = width-X+x, width-Y+y
            value = integral(p, q, a, b, x, y, width, X, Y)
            if i in boundary:
                start[u-M].append((j, *value))
            if j in boundary:
                end[i].append((width-M, *value))
            weight = local(u, width, x, y, X, Y,
                           both(-1, x, y, p, q, a, b), both(0, x, y, p, q, a, b))
            lo, hi = times(value, weight)
            middle[i].append((j, lo, hi) if x == y else (j, -hi, -lo))
    assert len(states) == 253 and sum(map(len, middle)) == 16005
    return start, middle, end


def apply(matrix, vector):
    out = []
    for row in matrix:
        low = high = 0
        for j, a, b in row:
            l, r = vector[j]
            p = a*l, a*r, b*l, b*r
            low += min(p)
            high += max(p)
        out.append((low//S, -((-high)//S)))
    return out


def verify(k, beta, v, z, tune, u):
    assert len(u) == 17 and min(u) > 0
    start, middle, end = transitions(beta, v, z, tune)
    x = apply(end, [(i*S, i*S) for i in u])
    for _ in range(k-2):
        x = apply(middle, x)
    y = apply(start, x)
    assert all(0 < a <= b < s*S for (a, b), s in zip(y, u))
    ratio = max(-((-b*10**6)//(s*S)) for (_, b), s in zip(y, u))
    print(k, "bins", z, "upper ratio in millionths at most", ratio)


def filter_limit():
    """A short norm certificate for a signed transfer matrix."""
    _, matrix, _ = transitions(F(".745"), F("1.069"), F("1.197"),
                               (.13, .56, .036, .016))
    scale = 10**24
    alpha = F(".99956633")
    assert 0 < alpha < 1
    norm = 22
    rows = []
    for row in matrix:
        rounded = []
        for j, low, high in row:
            a = ((low+high)*scale)//(2*S)
            assert (a-1)*S <= low*scale <= high*scale <= (a+1)*S
            rounded.append((j, a))
        assert sum(abs(a)+1 for _, a in rounded) <= norm*scale
        rows.append(rounded)
    n = len(rows)
    assert all(len(row) <= n for row in rows) and (alpha*scale).denominator == 1
    error = F(n, scale)*(7*norm**6+6*norm**5)
    # Exact integer product B^6(B-alpha*scale*Id) starting at B-alpha*scale*Id.
    power = [[0]*n for _ in rows]
    for i, row in enumerate(rows):
        for j, a in row:
            power[i][j] += a
        power[i][i] -= int(alpha*scale)
    for _ in range(6):
        prev, power = power, []
        for row in rows:
            value = [0]*n
            for j, a in row:
                value = [x+a*y for x, y in zip(value, prev[j])]
            power.append(value)
    bound = F(max(sum(map(abs, row)) for row in power), scale**7)+error
    print("Residual in millionths at most", (bound*10**6).__ceil__())
    assert bound < 1-alpha


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(7, F(".85"), F("1.082"), F("1.297"), (.14, .64, .033, .018),
           [1000000, 1030791, 1063084, 1096972, 1132555, 1169941, 1209245,
            1250593, 1294117, 1339962, 1388284, 1439249, 1493039, 1549849,
            1609888, 1673386, 1740587])
    verify(64, F(".755"), F("1.07"), F("1.21"), (.13, .57, .036, .016),
           [1000000, 1027109, 1055381, 1084878, 1115668, 1147823, 1181420,
            1216540, 1253272, 1291707, 1331945, 1374093, 1418263, 1464577,
            1513165, 1564165, 1617726])
    filter_limit()
    print("Squared norm checks passed")
