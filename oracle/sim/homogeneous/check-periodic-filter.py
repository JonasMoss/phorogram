"""Averaged insertion with redrawn endpoint increments and free interior cuts."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import exp, isqrt, sqrt
from pathlib import Path
from runpy import run_path
from sys import argv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

H = F(19, 160)
OMEGA16 = (4, 0, -3, -5, -6, -7, -7, -7, -6, -5, -4, -2, -1, 0, -1)
PROB = dict(enumerate((1, 3, 8, 16, 29, 52, 96, 179, 295, 382), start=22))
TAIL = (30903, 27478, 24090, 21445, 18957, 16258, 13047, 9192, 5389, 3003)
STEPS = range(16, 33)
BITS = range(2)
SCALE = 32000
PRECISION = 384
S = 1 << PRECISION
Q = 10**80
N = 8
BETA = F(".0558")
SLOPE = F(37, 2)
PRICE = F("7.035")-SLOPE*H*F(".872")
COUNT = 60
HERE = Path(__file__).resolve().parent
bounds = run_path(str(HERE / "check-finite-scores.py"))


def gain():
    """Lower bound on the normal selection gain per original edge."""
    sigma = bounds["root"](15-sum(F(w, 16)**2 for w in OMEGA16))[0]
    assert F(".39894")**2*2*F("3.14160") < 1
    total = 0
    assert len(TAIL) == len(PROB)
    for (s, num), cap in zip(PROB.items(), TAIL):
        p = F(num, 1000)
        norm, ray = bounds["primitives"](F(cap, 10000), True)
        assert (1-norm[0])/2 < min(p, 1-p)
        total += (s-16)*F(".39894")*(1-ray[1])
    return 2*sigma*bounds["root"](H**3)[0]*total


BONUS = F(int(gain()*10**8), 10**8)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(x, n, d = 1):
    assert d > 0
    p, q = x[0]*n, x[1]*n
    return min(p, q)//d, -((-max(p, q))//d)


def mul(x, y):
    a = x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]
    return min(a) >> PRECISION, -((-max(a)) >> PRECISION)


def divide(x, y):
    assert min(x[0], y[0]) > 0
    return x[0]*S//y[1], -((-x[1]*S)//y[0])


def constant(t):
    return (S*t).__floor__(), (S*t).__ceil__()


def exp_bound(x):
    x0, x1 = max(0, x[0], -x[1]), max(map(abs, x))
    assert x1 <= 64*S
    l, h = S, 2*S
    for j in range(150, 0, -1):
        l, h = S+((x0*l) >> (PRECISION+5))//j, S-(((-x1*h) >> (PRECISION+5))//j)
    for _ in range(5):
        l, h = (l*l) >> PRECISION, -((-h*h) >> PRECISION)
    if x[1] <= 0:
        return S*S//h, -((-S*S)//l)
    if x[0] < 0:
        l = S*S//h
    return l, h


def constants():
    def atan(x):
        a = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(110))
        return a, a+x**221/221
    a, b = atan(F(1, 5))
    c, d = atan(F(1, 239))
    lo, hi = 16*a-4*d, 16*b-4*c
    density = isqrt(int(2*S*S/hi)), isqrt(int(2*S*S/lo))+1
    r = isqrt(int(BETA**2*H**3*S*S/SCALE**2))
    return density, (r, r+1)


DENSITY, U = constants()


@cache
def half(p, j):
    x = plus(scale(U, p), constant(-F(j, 3)))
    sq = mul(x, x)
    assert 0 <= sq[0] <= sq[1] <= 64*S
    # Recurrence for twice the tilted half-line normal integral.
    a, b = S, S
    c, d = mul(x, DENSITY)
    lo, hi = a+c, b+d
    for i in range(2, 554):
        lower = a*(sq[0] if a > 0 else sq[1])
        upper = b*(sq[1] if b > 0 else sq[0])
        a, b, c, d = c, d, (lower >> PRECISION)//i, -((-upper >> PRECISION)//i)
        lo += c
        hi += d
        if i > 150 and max(abs(a), abs(b), abs(c), abs(d)) <= 100:
            break
    tail = max(abs(a), abs(b))+max(abs(c), abs(d))
    return lo-tail, hi+tail


@cache
def prefactor(q, j):
    v = plus(scale(U, q*j, 3), constant(-F(j*j, 18)))
    return exp_bound(v)


@cache
def tail(p, q, j):
    a, b = half(p, j), half(q, j)
    if p == q:
        y = scale(U, p)
        x = plus(y, constant(-F(j, 3)))
        d = plus(a, mul(y, plus(mul(x, a), DENSITY)))
    else:
        d = scale(plus(scale(b, q), scale(a, -p)), 1 if q > p else -1, abs(q-p))
    return d if not j else mul(d, prefactor(q, j))


@cache
def bins(a, f):
    p, q = a-f, a+f
    v = [tail(p, q, j) for j in range(N)]+[(0, 0)]
    z = [divide(plus(m, scale(n, -1)), v[0]) for m, n in zip(v, v[1:])]
    assert sum(l for l, h in z) <= S <= sum(h for l, h in z)
    return z


@cache
def moment(a, f):
    l, h = tail(a-f, a+f, 0)
    assert 0 < l <= h
    return l, h


def profile(q):
    """Cell coefficients times 16000. Cubics in units h^3/6."""
    a = {i: 0 for i in range(-15, q+16)}
    f = a.copy()
    cubic = 0

    def edge(i, j, w):
        # Integer weight w/1000.
        nonlocal cubic
        width = j-i
        assert 16 <= width <= 32
        a[i] += 8*w*width
        a[j] += 8*w*width
        f[i] += 8*w*width
        f[j] -= 8*w*width
        for k in range(1, width):
            f[i+k] += 16*w*(width-2*k)
        cubic -= w*width**3

    def mirrors(i, j, w):
        edge(i, j, w)
        edge(q-j, q-i, w)

    def repair(s, w):
        if s < 32 or s == q:
            mirrors(0, s, w)
        else:
            mirrors(0, s-16, w)
            mirrors(s-16, s, w)

    assert (1000*SLOPE).denominator == 1
    edge(0, q, int(1000*(q+31-SLOPE)))
    for s in range(16, q+16):
        u = PROB.get(s, 0)
        repair(s, u-1000)
        t = 1000*(s if s < 32 or s == q else 16)
        if u:
            # Insert the alternative short edge and repair its other end.
            d = s-16
            mirrors(d, s, -u)
            mirrors(0, q, u)
            repair(q+d, -u)
            t -= d*u
        for j, w in enumerate(OMEGA16, 1):
            f[s-j] += t*(w-16)
            f[q-s+j] -= t*(w-16)
    return a, f, F(cubic, 1000)


PROFILES = {q: profile(q) for q in STEPS}


@cache
def sites(p, q, r):
    z = []
    for j in range(q):
        z.append(tuple(PROFILES[p][k].get(p+j, 0)+PROFILES[q][k][j]+PROFILES[r][k].get(j-q, 0)
                       for k in (0, 1)))
    return z


def observations(p, q, x):
    prev = sites(16, p, q)[p-1] if not x else sites(p, q, 16)[0]
    return prev, sites(p, q, 16)[x]


@cache
def cost(v, q, r):
    z = BETA*(H**3*(PROFILES[q][2]+PROFILES[r][2])/12-v*PRICE-BONUS)
    return exp_bound(constant(z))


def mid(v):
    lo, hi = v
    a = ((lo+hi)*Q+S)//(2*S)
    assert (a-1)*S <= lo*Q <= hi*Q <= (a+1)*S
    return a


@cache
def cells(p, q, r, x, X):
    out = sites(p, q, r)[x:]
    if X:
        out = out+[sites(q, r, 16)[0]]
    return out


def base(u, e, f, x, y, v, X, Y, w, R, T):
    # Average the two profiles by adding their coefficients at twice the scale.
    p, q, r = u+e-x, v+x-X, w+X-R
    P, Q0, R0 = u+f-y, v+y-Y, w+Y-T
    l, h = cost(v, q, Q0)
    left, right = cells(p, q, r, x, X), cells(P, Q0, R0, y, Y)
    assert len(left) == len(right) == v
    for (a, g), (b, t) in zip(left, right):
        lo, hi = moment(a+b, abs(g+t))
        l, h = (l*lo) >> PRECISION, -((-h*hi) >> PRECISION)
    return mid((l, h))


@cache
def choose(u, w, x):
    if u == 16 or w == 32:
        assert x == 0
        return [F(1)]*(2*N-1)
    return [parameter(u, w, x, i) for i in range(1-N, N)]


@cache
def weights(u, v, w, x, y):
    return [constant(a*b) for a, b in zip(choose(u, v, x), choose(u, w, y))]


def adaptive(u, e, f, x, y, v, X, Y):
    if u == 16:
        assert not (x or y)
        return Q
    l, r = observations(u+e-x, v+x-X, x)
    a, b = observations(u+f-y, v+y-Y, y)
    left = bins(l[0]+a[0], l[1]+a[1])
    right = bins(r[0]+b[0], -r[1]-b[1])
    wt = weights(u, v-X, v-Y, x, y)
    lo = hi = 0
    for i, (m, n) in enumerate(left):
        for j, (s, t) in enumerate(right):
            u0, u1 = wt[N-1+i-j]
            lo += m*s*u0
            hi += n*t*u1
    return mid((lo//(S*S), -((-hi)//(S*S))))*(-1 if x != y else 1)


def parameter(u, w, x, i):
    # Floating point only selects rational witness coefficients.
    m = u+w-39
    e = (0.6008+0.0406*m)*(i/3-0.0065*(u-w-1))
    r = exp(-sqrt((0.1724+0.0095*m)**2+e*e))
    t = F(round(10000*r/(1+sqrt(1-r*r))), 10000)
    assert 0 <= t < 1
    return (2*t if x else 1+t*t)/(1-t*t)


def reverse(s):
    u, e, f, x, y, v, X, Y = s
    return u, f, e, y, x, v, Y, X


def build():
    states = []
    for u in STEPS:
        for e, f, x, y in product(BITS, repeat=4):
            if not (16 <= u-x <= u-x+e <= 32 and 16 <= u-y <= u-y+f <= 32):
                continue
            for v, X, Y in product(STEPS, BITS, BITS):
                if 16 <= v-X <= v-X+x <= 32 and 16 <= v-Y <= v-Y+y <= 32:
                    states.append((u, e, f, x, y, v, X, Y))
    # Collapse simultaneous interchange of the two paths.
    reps = [s for s in states if s <= reverse(s)]
    idx = {s: i for i, s in enumerate(reps)}
    assert len(states) == 16005
    lookup = {s: idx[min(s, reverse(s))] for s in states}
    start = [idx[u, 0, 0, 0, 0, v, 0, 0] for u, v in product(STEPS, repeat=2)]
    out = []
    for s in reps:
        u, e, f, x, y, v, X, Y = s
        row = []
        for w, R, T in product(STEPS, BITS, BITS):
            j = lookup.get((v, x, y, X, Y, w, R, T))
            if j is not None:
                a = base(*s, w, R, T)
                assert a >= 1
                row.append((j, a))
        out.append((x == y == 0, adaptive(*s), row))
    return out, start


def propose(rows, start):
    # Short floating point calculation to propose a positive vector.
    # All claims made with this vector are verified using only integers.
    rough = [(b, c/Q, [(j, a/Q) for j, a in row]) for b, c, row in rows]
    prev = [0.0]*len(rows)
    for i in start:
        prev[i] = 1.
    for k in range(12):
        fixed = k in (0, 10, 11)
        prev = [(int(b) if fixed else c)*sum(a*prev[j] for j, a in row) for b, c, row in rough]
    u = [round(prev[i]*10**10) for i in start]
    assert min(u) > 0
    return u


def verify(rows, start, u):
    values = [(0, 0)]*len(rows)
    for i, v in zip(start, u):
        values[i] = (v*Q, 0)
    den = Q*Q
    for k in range(COUNT):
        fixed = k in (0, COUNT-2, COUNT-1)
        budget = max(abs(x)+d for x, d in values)
        out = []
        for ok, c, row in rows:
            if fixed and not ok:
                out.append((0, 0))
                continue
            # a to within 1, x to within d.
            val = 0
            err = len(row)*budget
            for j, a in row:
                x, d = values[j]
                val += a*x
                err += a*d
            # Add two for the error division and centre rounding.
            if fixed:
                out.append((val//Q, 2+err//Q))
            else:
                out.append((val*c//den, 2+(err*(abs(c)+1)+abs(val))//den))
        values = out
    ratio = 0
    for i, v in zip(start, u):
        x, d = values[i]
        assert 0 < x-d <= x+d < v*Q
        ratio = max(ratio, -((-(x+d)*10**6)//(Q*v)))
    assert ratio <= 850486
    print('Periodic transfer ratio in millionths at most', ratio)


def audit():
    """Compare profiles to individual repairs on deterministic cycles."""
    from bisect import bisect_left, bisect_right
    from itertools import accumulate

    for q0 in STEPS:
        widths = (q0, 16, 48-q0, 32, 17, 31, 25, 16)
        n, k = sum(widths), len(widths)
        z = [(i*i+23*i+q0) % 131-65 for i in range(n)]
        r = [(i*i*i+7*i+q0) % 113 for i in range(n)]
        cuts = list(accumulate(widths, initial=0))[:-1]
        cuts = [j+m for m in (-n, 0, n) for j in cuts]

        def score(x, y):
            # Multiply by 16 and set both the cubic unit and tau to 1.
            d = y-x
            assert 16 <= d <= 32
            return (8*d*(r[x % n]+z[x % n]+r[y % n]-z[y % n])-16*d**3
                    +16*sum((d-2*l)*z[(x+l) % n] for l in range(1, d)))

        def path(xs):
            return sum(score(x, y) for x, y in zip(xs, xs[1:]))

        expected = 0
        for m, q in enumerate(widths):
            cell = sites(widths[m-1], q, widths[(m+1) % k])
            j = cuts[k+m]
            expected += (16000*PROFILES[q][2]
                         +sum(r[j+l]*a+z[j+l]*f for l, (a, f) in enumerate(cell)))
        actual = -1000*SLOPE*path(cuts[k:2*k+1])
        for i in range(n):
            l = bisect_right(cuts, i-16)-1
            m = bisect_left(cuts, i+16)
            actual += 1000*path(cuts[l:m+1])
            for sign, h0 in ((-1, l), (1, m)):
                x = cuts[h0]
                a = abs(i-x)
                route = sorted([i, x] if i in cuts or a < 32 else [i, i+sign*16, x])
                p = PROB.get(a, 0)
                short = abs(route[1]-route[0]) if sign > 0 else route[-1]-route[-2]
                actual -= (1000-p)*path(route)
                if p:
                    y = cuts[h0+sign]
                    w = i+16*sign
                    alt = [i, w, y]
                    if abs(y-w) >= 32:
                        alt.append(w+16*sign)
                    actual += p*(score(min(x, y), max(x, y))-path(sorted(alt)))
                tilt = sum((b-16)*z[(i+sign*j) % n] for j, b in enumerate(OMEGA16, 1))
                actual -= sign*((1000-p)*short+p*16)*tilt
        assert actual == expected
    print("Periodic repair checks passed", flush=True)



if __name__ == "__main__":
    if argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: check-periodic-filter.py [--check]")
    assert PRICE == F("5.119325")
    assert (944-SLOPE)*H*F(".872")-PRICE == F("90.7162")
    assert SLOPE*H*F("1.0426")+PRICE < F("7.41")
    assert BONUS == F("5.60097574")
    audit()
    if argv[1:]:
        raise SystemExit
    rows, start = build()
    print("Rows and entries", len(rows), sum(len(row) for _, _, row in rows), flush=True)
    verify(rows, start, propose(rows, start))
