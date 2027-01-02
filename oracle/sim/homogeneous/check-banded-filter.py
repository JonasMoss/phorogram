"""Integer enclosures for the cyclic first-order filter under a banded tilt.

No third-party dependencies. Run with python3 check-banded-filter.py.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import exp, isqrt, sqrt
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

H, BETA = F(19, 160), F("1.10")
PRICE = F("1.0426")
ALPHA = F(".99984")
X0, Y0 = F(".8661"), F(".9637")
LAGS = [-758, -350, -150, -25, 54, 103, 134, 154, 165, 170, 169, 158, 130, 68]
G = F(".0190277468")
BINS, STEP = 24, 8
K, T = 26, 112  # Degrees strictly below these cutoffs.
S, Q = 10**64, 10**26
ONE = S, S


def constant(x):
    a = x*S
    return a.__floor__(), a.__ceil__()


def root(x):
    i = isqrt((x*S*S).__floor__())
    return i, i+1


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, n, d=1):
    assert d > 0
    x, y = a[0]*n, a[1]*n
    return min(x, y)//d, -((-max(x, y))//d)


def mul(a, b):
    c = a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]
    return min(c)//S, -((-max(c))//S)


def magnitude(a):
    return max(map(abs, a))


def exp_bounds(value):
    """Taylor at |value|/16 by Horner, then four squarings."""
    assert magnitude(value) <= 32*S
    x = max(0, value[0], -value[1])
    y = magnitude(value)
    lo, hi = S, 2*S
    for j in range(90, 0, -1):
        lo, hi = S+x*lo//(16*S*j), S-((-y*hi)//(16*S*j))
    for _ in range(4):
        lo, hi = lo*lo//S, -((-hi*hi)//S)
    if value[1] <= 0:
        return S*S//hi, -((-S*S)//lo)
    if value[0] < 0:
        lo = S*S//hi
    return lo, hi


def check_symbol():
    """Constant terms of (1-symbol)^n via integer Laurent polynomials."""
    c = int((1-X0)*10000)
    assert F(c, 10000) == 1-X0
    assert len(LAGS) == 14
    weights = [-i for i in reversed(LAGS)]+[c]+[-i for i in LAGS]
    radius = F(sum(map(abs, weights)), 10000)
    assert 0 < 1-Y0 < radius < F(".66")
    a = [1]
    bound = F(0)
    for n in range(1, 121):
        row = [0]*(len(a)+28)
        for j, w in enumerate(weights):
            for i, v in enumerate(a):
                row[i+j] += w*v
        a = row
        z = F(row[14*n], 2*10000**n)+(1-Y0)**n
        bound += z*F(n-1, n)
    bound += F(3, 2)*radius**121/(1-radius)
    assert bound < G


def normal_density():
    def atan(t):
        a = sum((-1)**i*t**(2*i+1)/(2*i+1) for i in range(60))
        return a, a+t**121/121
    a, b = atan(F(1, 5))
    c, d = atan(F(1, 239))
    return root(1/(32*b-8*c))[0], root(1/(32*a-8*d))[1]


PHI = normal_density()


def half_line(s):
    """Integral of exp(sv) phi(v) on v >= 0."""
    assert magnitude(s) <= 3*S
    a, b = (S//2, S//2), mul(s, PHI)
    value, square = plus(a, b), mul(s, s)
    for j in range(1, 81):
        a = scale(mul(square, a), 1, 2*j)
        b = scale(mul(square, b), 1, 2*j+1)
        value = plus(value, plus(a, b))
    # Two-term ratios in absolute value are below 1/2.
    tail = magnitude(a)+magnitude(b)
    return plus(value, (-tail, tail))


def midpoint(v):
    """Integer centre in units of 1/Q, guaranteed error <= 1/Q."""
    j = ((v[0]+v[1])*Q+S)//(2*S)
    assert (j-1)*S <= v[0]*Q <= v[1]*Q <= (j+1)*S
    return j


@cache
def moments(t, j):
    """E exp(tR) (Z/8)^n 1_{(R+Z)/2 >= j/STEP}, n < T+K-1."""
    b = constant(F(j, STEP))
    s = plus(t, scale(b, -1))
    j0 = half_line(s)

    def recurrence(sign):
        # Integrals of ((b+sign*v)/8)^n exp(sv) phi(v) on v>=0.
        g = plus(b, scale(s, sign))
        last, p, values = (0, 0), scale(PHI, sign), [j0]
        for n in range(T+K):
            value = plus(plus(mul(g, values[-1]), p), scale(last, n, 8))
            last = values[-1]
            values.append(scale(value, 1, 8))
            p = scale(mul(p, b), 1, 8)
        return values

    u, v = recurrence(1), recurrence(-1)
    w = exp_bounds(mul(b, plus(t, scale(b, -1, 2))))
    result = []
    for n in range(T+K-1):
        inner = plus(plus(u[n+2], v[n+2]), scale(mul(b, v[n+1]), -1, 4))
        result.append(midpoint(scale(mul(w, inner), 64, n+1)))
    return result, sum(map(abs, result))


L = [F(i, 10000) for i in LAGS]
SIGMA = X0+2*sum(L)
C1 = sum((4*j-2)*r for j, r in enumerate(L, 1))
C3 = SIGMA-X0-L[0]
C4 = sum(4*j*j*r for j, r in enumerate(L, 1))
D = X0*X0-L[0]**2
DELTA = X0*Y0/D-1
GAMMA = -L[0]*Y0/D
assert F(".12") < DELTA < F(".125") and 0 < GAMMA < F(".1")
B = root(BETA**2*H**3*Y0)
CROSS = [ONE]
for i in range(1, K):
    CROSS.append(scale(CROSS[-1], 64*GAMMA.numerator, GAMMA.denominator*i))


def projected(t, lam, weighted):
    """Integrate (Z/8)^k times the diagonal Taylor polynomial, per bin."""
    assert 0 <= t[0] and 5*(t[1]+magnitude(lam)) <= 8*S
    # Coefficients in powers of Z/8.
    coeff = [ONE, scale(lam, 8)]
    d = constant(-64*DELTA)
    for n in range(2, T):
        value = plus(scale(mul(lam, coeff[-1]), 8), mul(d, coeff[-2]))
        coeff.append(scale(value, 1, n))
    c = list(map(midpoint, coeff))
    err = sum(map(abs, c))+T
    tails = []
    for j in range(BINS):
        m, msum = moments(t, j)
        # For integer centres u,v with errors <=1, the product error
        # is at most |u|+|v|+1. S/Q^2 is integral.
        error = err+msum
        row = []
        for k in range(K):
            a = sum(x*y for x, y in zip(c, m[k:]))
            row.append(scale((a-error, a+error), S//(Q*Q)))
        tails.append(row)
    tails.append([(0, 0)]*K)

    out, error = [], 0
    for left, right in zip(tails, tails[1:]):
        row = []
        for k, (x, y) in enumerate(zip(left, right)):
            interval = plus(x, scale(y, -1))
            if weighted:
                interval = mul(interval, CROSS[k])
            lo, hi = interval[0]*Q//S, -((-interval[1]*Q)//S)
            row.append((lo+hi)//2)
            error = max(error, hi-row[-1])
        out.append(row)
    return out, error, max(sum(map(abs, p)) for p in out)


@cache
def shifts(a, b, f, g):
    return (SIGMA*f+C3*b)/4, (SIGMA*g-C3*a)/4


@cache
def cluster(a, b, f, g):
    """Signed polynomial moments grouped by the difference of bin indices.

    Arguments are four times the actual two radial and two linear weights.
    """
    if (a, b, f, g) > (b, a, -g, -f):
        value, rows = cluster(b, a, -g, -f)
        return value, rows[::-1]
    m, n = shifts(a, b, f, g)
    lam = (X0*m-L[0]*n)/D
    mu = (L[0]*m-X0*n)/D
    assert 0 <= a <= 128 and 0 <= b <= 128
    left, el, al = projected(scale(B, a, 4), scale(B, lam.numerator, lam.denominator), True)
    right, er, ar = projected(scale(B, b, 4), scale(B, mu.numerator, mu.denominator), False)
    error = K*el*er+el*ar+er*al
    entries = [0]*(2*BINS-1)
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            entries[BINS-1+i-j] += sum(x*y for x, y in zip(p, q))
    bounds = [scale((z-BINS*error, z+BINS*error), S//(Q*Q)) for z in entries]
    correction = (m*lam-n*mu)
    return correction, bounds


@cache
def coefficient(u, w, x):
    """Magnitudes. Signs are applied after integration."""
    if u == 16 or w == 32:
        assert x == 0
        return [F(1)]*(2*BINS-1)
    out = []
    for j in range(1-BINS, BINS):
        # Floating point only proposes rational witnesses.
        d = .87*(1+.030*(u+w-40))*(j/STEP+.020*(u-w-1))
        r = exp(-sqrt(.16**2+d*d))
        t = F(round(10000*r/(1+sqrt(1-r*r))), 10000)
        assert 0 <= t < 1
        a = (2*t if x else 1+t*t)/(1-t*t)
        assert 0 < a <= 3
        out.append(a)
    return out


@cache
def weights(u, w, z, x, y):
    return [constant(a*b) for a, b in zip(coefficient(u, w, x), coefficient(u, z, y))]


def geometry(state, following):
    """Two outgoing gaps, four local weights scaled by four and the energy."""
    u, e, f, x, y = state
    v, h, k, X, Y = following
    assert (h, k) == (x, y)
    p, q = u-x+e, v-X+x
    P, r = u-y+f, v-Y+y
    a = x*(p+q)+y*(P+r)
    b = (1-x)*(p+q)+(1-y)*(P+r)
    l = x*(q-p)+2*(1-x)*(2-p)+y*(r-P)+2*(1-y)*(2-P)
    g = (1-x)*(q-p)+2*x*(q-2)+(1-y)*(r-P)+2*y*(r-2)
    norm = l*l+g*g+sum(4*(q+r-2*x-2*y-4*j)**2 for j in range(1, v-1))
    energy = (SIGMA*norm-C1*(a+b)**2+2*C3*a*b)/16+C4*v
    return q, r, a, b, l, g, energy


def entry(state, following):
    """Interval for one transfer entry in units of 1/S."""
    u, _, _, x, y = state
    v, _, _, X, Y = following
    q, r, a, b, l, g, energy = geometry(state, following)
    correction, rows = cluster(a, b, l, g)
    exponent = (v*(G-BETA*H*PRICE)-BETA*H**3*F(q**3+r**3, 12)
                +BETA**2*H**3*(energy-correction)/2)
    factor = mul(exp_bounds(constant(exponent)), root(Y0*Y0/D))

    assert K == 26 and T == 112
    # Integral error before the external factor and rational coefficients.
    err = F(55000**2, 8**K)+F(2*1500000000**2, 2**T)
    bound = constant(9*err)[1]
    value = -bound, bound
    for row, weight in zip(rows, weights(u, v-X, v-Y, x, y)):
        value = plus(value, mul(row, weight))
    assert value[0] > 0
    return scale(mul(value, factor), 1 if x == y else -1)


STEPS = range(16, 33)
BITS = range(2)
STATES = [(u, e, f, x, y) for u in STEPS for e, f, x, y in product(BITS, repeat=4)
          if 16 <= u-x <= u-x+e <= 32 and 16 <= u-y <= u-y+f <= 32]


def matrix():
    index = {s: i for i, s in enumerate(STATES)}
    rows = []
    for state in STATES:
        x, y = state[-2:]
        row = []
        for v, X, Y in product(STEPS, BITS, BITS):
            following = v, x, y, X, Y
            if following in index:
                row.append((index[following], *entry(state, following)))
        rows.append(row)
    assert len(rows) == 253 and sum(map(len, rows)) == 16005
    return rows


def verify(rows):
    """Infinity-norm test for T^6(T-ALPHA I) using exact integer powers."""
    size = len(rows)
    scale = 10**22
    assert 0 < ALPHA < 1 and (scale*ALPHA).denominator == 1
    mids, err, norm = [], 0, 0
    for row in rows:
        b = []
        rad, total = 0, 0
        for j, lo, hi in row:
            m = ((lo+hi)*scale+S)//(2*S)
            b.append((j, m))
            rad += max(hi*scale-m*S, m*S-lo*scale)
            total += abs(m)
        err = max(err, rad)
        norm = max(norm, total)
        mids.append(b)
    err = F(err, S*scale)
    norm = F(norm, scale)+err
    power = [[0]*size for _ in rows]
    for i, row in enumerate(mids):
        for j, a in row:
            power[i][j] = a
        power[i][i] -= int(scale*ALPHA)
    error = err
    for n in range(6):
        total = max(sum(map(abs, row)) for row in power)
        error = norm*error+err*F(total, scale**(n+1))
        previous, power = power, []
        for row in mids:
            value = [0]*size
            for j, a in row:
                value = [x+a*y for x, y in zip(value, previous[j])]
            power.append(value)
    residual = F(max(sum(map(abs, row)) for row in power), scale**7)+error
    print("Residual in millionths at most", (residual*10**6).__ceil__())
    assert residual <= F(12, 10**6) < 1-ALPHA


def cycles(k, n):
    """All rooted paths by successive gaps, independent of the state encoding."""
    def lists(i, left):
        if left == 1:
            if n-i in STEPS:
                yield (i,)
        else:
            for step in STEPS:
                if 16*(left-1) <= n-i-step <= 32*(left-1):
                    for suffix in lists(i+step, left-1):
                        yield (i,)+suffix
    return list(lists(0, k))


def filters(paths, k, n):
    """Apply coordinate differences to unit vectors on the feasible set."""
    rows = {p: {p: F(1)} for p in paths}
    for j in range(1, k):
        new = {}
        for p in paths:
            left = p[:j]+(p[j]-1,)+p[j+1:]
            if left not in rows:
                new[p] = rows[p]
                continue
            u = p[j]-p[j-1]
            w = (p+(n,))[j+1]-p[j]
            b = (p[j]*11) % (2*BINS-1)
            keep, sub = (coefficient(u, w, bit)[b] for bit in BITS)
            assert keep**2-sub**2 == 1
            row = {q: c*keep for q, c in rows[p].items()}
            for q, c in rows[left].items():
                assert q not in row
                row[q] = -c*sub
            new[p] = row
        rows = new
    return rows


def profiles(path, n):
    """Twice the coefficients found by adding separate edges."""
    a, f = [0]*n, [0]*n
    for start, end in zip(path, path[1:]+(n,)):
        p = end-start
        a[start] += p
        a[end % n] += p
        f[start] += p
        f[end % n] -= p
        for j in range(1, p):
            f[start+j] += 2*(p-2*j)
    return a, f


def audit():
    # Direct cyclic convolution in units of 1/10000.
    assert X0*10000 == 8661
    states = set(STATES)
    count = 0
    for k, n in [(3, 52), (3, 92), (4, 67)]:
        paths = cycles(k, n)
        rows = filters(paths, k, n)
        data = {p: profiles(p, n) for p in paths}
        for h in paths:
            u = [h[i]-h[i-1]+(n if i == 0 else 0) for i in range(k)]
            choices = {}
            for x, y in product([(0,)+s for s in product(BITS, repeat=k-1)], repeat=2):
                row = [(u[i], x[i-1], y[i-1], x[i], y[i]) for i in range(k)]
                if not all(t in states for t in row):
                    continue
                p, q = [tuple(h[i]-bit[i] for i in range(k)) for bit in (x, y)]
                a, f = [[s+t for s, t in zip(left, right)] for left, right in zip(data[p], data[q])]

                def convolution(j):
                    return 8661*f[j]+sum(r*(f[(j-l) % n]+f[(j+l) % n])
                                         for l, r in enumerate(LAGS, 1))

                lf = list(map(convolution, range(n)))
                energy = 0
                sign = F(1)
                for i, t in enumerate(row):
                    nxt, j = row[(i+1) % k], h[i]
                    gap, other, A, B0, l, g, e = geometry(t, nxt)
                    assert (A, B0, l, g) == (a[j-1], a[j], f[j-1], f[j])
                    assert (gap, other) == tuple((s+(n,))[i+1]-s[i] for s in (p, q))
                    m, r = shifts(A, B0, l, g)
                    assert (40000*m, 40000*r) == (lf[j-1], lf[j])
                    energy += e
                    if i:
                        for v in (x, y):
                            w = nxt[0]-v[(i+1) % k]
                            sign *= (-1)**v[i]*coefficient(t[0], w, v[i])[(j*11) % (2*BINS-1)]
                assert energy*160000 == sum(g*z for g, z in zip(f, lf))
                choices[p, q] = sign
            expected = {(p, q): a*b for p, a in rows[h].items() for q, b in rows[h].items()}
            assert choices == expected
            count += len(expected)
    print(count, "cyclic terms passed")


if __name__ == "__main__":
    check_symbol()
    audit()
    if sys.argv[1:] != ["--check"]:
        if sys.argv[1:]:
            raise SystemExit("usage: check-banded-filter.py [--check]")
        verify(matrix())
