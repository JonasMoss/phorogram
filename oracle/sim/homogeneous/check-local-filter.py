"""Integer enclosures for the squared-norm bound on grouped Brownian scores."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt

S = 10**85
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

    @cache
    def coefficient(u, w, x):
        if u == M or w == 2*M:
            assert x == 0
            return F(1)
        # r=2t/(1+t^2) so both coefficients are rational.
        t = F(tune-u-w, 200)
        assert 0 < t < 1
        return (-2*t if x else 1+t*t)/(1-t*t)

    @cache
    def magnitude(z):
        return floor(abs(z)), ceil(abs(z))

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
            weight = coefficient(u, width-X, x)*coefficient(u, width-Y, y)
            lo, hi = times(value, magnitude(weight))
            middle[i].append((j, lo, hi) if weight > 0 else (j, -hi, -lo))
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
    _, matrix, _ = transitions(F(".8"), F("1.076"), F("1.267"), 106)
    scale = 10**18
    alpha = F(".99910887")
    assert 0 < alpha < 1
    norm = 13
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
    error = F(n, scale)*(5*norm**4+4*norm**3)
    # Exact integer product B^4(B-alpha*scale*Id) starting at B-alpha*scale*Id.
    power = [[0]*n for _ in rows]
    for i, row in enumerate(rows):
        for j, a in row:
            power[i][j] += a
        power[i][i] -= int(alpha*scale)
    for _ in range(4):
        prev, power = power, []
        for row in rows:
            value = [0]*n
            for j, a in row:
                value = [x+a*y for x, y in zip(value, prev[j])]
            power.append(value)
    bound = F(max(sum(map(abs, row)) for row in power), scale**5)+error
    print("Residual in millionths at most", (bound*10**6).__ceil__())
    assert bound < 1-alpha


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(7, F(".895"), F("1.088"), F("1.341"), 102,
           [1000000, 1032517, 1066711, 1102692, 1140578, 1180498, 1222591,
            1267006, 1313903, 1363459, 1415861, 1471314, 1530040, 1592279,
            1658292, 1728363, 1802800])
    verify(64, F(".8"), F("1.076"), F("1.276"), 106,
           [1000000, 1028831, 1058978, 1090517, 1123530, 1158104, 1194333,
            1232317, 1272163, 1313986, 1357910, 1404067, 1452598, 1503656,
            1557405, 1614021, 1673693])
    filter_limit()
    print("Squared norm checks passed")
