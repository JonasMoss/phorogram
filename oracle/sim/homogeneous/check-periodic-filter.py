"""Averaged insertion with redrawn endpoint increments and free interior cuts."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import exp, factorial, isqrt, sqrt
from sys import argv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

H = F(19, 160)
D = 32
TAIL = (1862734, 1534123, 1318013, 1150352, 1009993, 887149, 776424, 674492, 579135, 488779, 402253, 318642, 237205, 157313, 78415, 2)
PROB = (
    (1, 1, 1, 2, 2, 3, 4, 5, 7, 8),
    (0, 1, 2, 1, 2, 3, 3, 4, 4, 26),
    (0, 0, 1, 1, 1, 1, 1, 1, 24, 29),
    (0, 0, 0, 0, 0, 0, 0, 20, 25, 30),
    (0, 0, 0, 0, 0, 0, 13, 20, 25, 30),
    (0, 0, 0, 0, 0, 7, 13, 20, 26, 29),
    (0, 0, 0, 0, 3, 6, 12, 20, 26, 30),
    (0, 0, 0, 1, 2, 6, 11, 19, 25, 30),
    (0, 0, 0, 0, 1, 5, 10, 17, 24, 30),
    (0, 0, 0, 0, 1, 3, 9, 16, 24, 30),
    (0, 0, 0, 0, 1, 2, 7, 14, 24, 30),
    (0, 0, 0, 0, 0, 1, 6, 14, 24, 31),
    (0, 0, 0, 0, 0, 1, 4, 12, 23, 31),
    (0, 0, 0, 0, 0, 1, 3, 11, 22, 30),
    (0, 0, 0, 0, 0, 0, 2, 9, 21, 30),
    (0, 0, 0, 0, 0, 0, 1, 7, 20, 30),
    (0, 0, 0, 0, 0, 0, 1, 7, 20, 30),
)
STEPS = range(16, 33)
BITS = range(2)
SCALE = 4*D
PRECISION = 448
S = 1 << PRECISION
Q = 10**94
N = 8
BETA = F(".048")
SLOPE = 17
PRICE = F("6.95")-SLOPE*H*F(".872")
COUNT = 72
GAMMA = F(24,25)
# Upper bound on 3/2*(log gamma + 1/gamma - 1).
SHIFT = F(3,2)*(1/GAMMA-1-sum((1-GAMMA)**j/j for j in range(1,6)))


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
    r = isqrt(int(BETA**2*H**3*GAMMA*S*S/SCALE**2))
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


@cache
def selection(n):
    """A lower bound on phi(Phi^{-1}(n/D))."""
    assert 0 <= n <= D
    if not n or n == D:
        return F(0)
    u = min(n, D-n)
    cap = F(TAIL[u-1], 10**6)
    phi0 = F(".3989422")
    assert 2*phi0**2*F("3.141593") < 1 and 0 <= cap <= 3
    # Taylor polynomials of odd order for exp(-x^2/2) and its integral.
    v = [(-cap*cap/2)**k/factorial(k) for k in range(40)]
    assert phi0*cap*sum(a/(2*k+1) for k,a in enumerate(v)) > F(1,2)-F(u,D)
    return phi0*sum(v)


def lower_root(x):
    return F(isqrt(int(x*10**24)), 10**12)


def profile(q):
    """Cell coefficients times 2D and an upper bound for the constant."""
    a = {i: 0 for i in range(-15, q+16)}
    f = a.copy()
    cubic = endpoint = bonus = 0

    def edge(i,j,w,last=False):
        nonlocal cubic,endpoint
        width = j-i
        assert 16 <= width <= 32
        a[i] += w*width
        f[i] += w*width
        if last:
            endpoint += (-w)*width
        else:
            a[j] += w*width
            f[j] -= w*width
        for k in range(1,width-15*last):
            f[i+k] += 2*w*(width-2*k)
        cubic -= w*width**3

    def both(path,w):
        nonlocal cubic, endpoint
        # Add the retained edges and their mirrors. The mirror reverses f.
        i = 0
        for m,width in enumerate(path):
            last = m+1 == len(path)
            j = i+width
            edge(i,j,-w,last)
            if last:
                a[q-i] -= w*width
                f[q-i] += w*width
                for k in range(1,width-15):
                    f[q-i-k] += 2*w*(width-2*k)
                endpoint += w*width
                cubic += w*width**3
            else:
                edge(q-j,q-i,-w)
            i = j

    edge(0,q,int(D*(q+63-SLOPE)))
    for span in range(32,q+32):
        other = (span-16,16) if span < 48 else (span-32,16,16)
        d = span-q-16
        base = (q,16+d) if d >= 0 else (32,) if span == q else other
        n = PROB[q-16][d-6] if d >= 6 else 0
        assert sum(base) == sum(other) == span
        both(base,D-n)
        both(other,n)
        bonus += d*selection(n)
    gain = lower_root(H**3)*(endpoint*F(".7978844")/D+2*lower_root(15)*bonus)
    c = H**3*F(cubic,6*D)-F(int(gain*10**9),10**9)
    return a,f,c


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
    z = v*SHIFT+BETA*((PROFILES[q][2]+PROFILES[r][2])/2-v*PRICE)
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
    # Average two profiles in units 1/(2D) by adding in units 1/(4D).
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
    e = (.6481+.0446*m)*(i/3-.0030*(u-w-1))
    r = exp(-sqrt((.1883+.0098*m)**2+e*e))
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
    assert ratio <= 781037
    print('Periodic transfer ratio in millionths at most', ratio)


def audit():
    """Evaluate individual repairs directly on short cycles, in rational units."""
    from bisect import bisect_left, bisect_right
    from itertools import accumulate

    assert len(PROB) == 17 and all(len(row) == 10 for row in PROB)
    assert (D*SLOPE).denominator == 1
    assert PRICE == F("5.18965")
    assert (944-SLOPE)*H*F(".872")-PRICE == F("90.8012")
    assert PRICE+SLOPE*H*F("1.0426") < F("7.295")
    assert PRICE+(64+SLOPE)*H*F("1.0426") < F("15.219")

    for q0 in STEPS:
        widths = (q0, 16, 48-q0, 32, 17, 31, 25, 16)
        n, k = sum(widths), len(widths)
        z = [(i*i+23*i+q0) % 131-65 for i in range(n)]
        r = [(i*i*i+7*i+q0) % 113 for i in range(n)]
        cuts = list(accumulate(widths, initial=0))[:-1]
        cuts = [j+m for m in (-n, 0, n) for j in cuts]
        tau = lower_root(H**3)
        cubic = H**3/6

        def edge(x, y, center=None):
            # Synthetic values already include tau. Zero redrawn cells for now.
            def keep(i):
                return center is None or abs(i-center) >= 16

            d = y-x
            assert 16 <= d <= 32
            score = -cubic*d**3
            for i, sign in [(x, 1), (y, -1)]:
                if keep(i):
                    score += F(d*(r[i % n]+sign*z[i % n]), 2)
            return score+sum((x+y-2*j)*z[j % n] for j in range(x+1, y) if keep(j))

        def score(xs, center=None):
            return sum(edge(x, y, center) for x, y in zip(xs, xs[1:]))

        def repair(i, x, q):
            s = abs(x-i)
            sign = 1 if x > i else -1
            b = [x, i+16*sign, i]
            if s >= 48:
                b.insert(1, i+32*sign)
            a = [x, i] if s == 32 and q == 32 else b
            d = s-q-16
            if d >= 0:
                a = [x, x-q*sign, i]
            num = PROB[q-16][d-6] if d >= 6 else 0
            p = F(num, D)
            mean = (1-p)*abs(a[-2]-i)+p*abs(b[-2]-i)
            gain = tau*(F(".7978844")*mean+lower_root(15)*d*selection(num))
            return (1-p)*score(sorted(a), i)+p*score(sorted(b), i)+gain

        actual = -SLOPE*score(cuts[k:2*k+1])
        for i in range(n):
            l = bisect_right(cuts, i-32)-1
            m = bisect_left(cuts, i+32)
            actual += score(cuts[l:m+1])
            actual -= repair(i, cuts[l], cuts[l+1]-cuts[l])
            actual -= repair(i, cuts[m], cuts[m]-cuts[m-1])

        predicted = 0
        for m, q in enumerate(widths):
            cell = sites(widths[m-1], q, widths[(m+1) % k])
            y = cuts[k+m]
            predicted += PROFILES[q][2]+F(sum(r[y+l]*a+z[y+l]*b
                                             for l, (a, b) in enumerate(cell)), 2*D)
        assert 0 <= predicted-actual < F(k, 10**9)
    print("Periodic repair checks passed", flush=True)



if __name__ == "__main__":
    if argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: check-periodic-filter.py [--check]")
    audit()
    if argv[1:]:
        raise SystemExit
    rows, start = build()
    print("Rows and entries", len(rows), sum(len(row) for _, _, row in rows), flush=True)
    verify(rows, start, propose(rows, start))
