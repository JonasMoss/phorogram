"""Integer enclosures for the squared-norm bound on grouped Brownian scores."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import exp, factorial, isqrt, sqrt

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
    assert 0 <= low <= high <= 32*S
    # Exp(x/16) by Horner. Bound the discarded tail in the innermost
    # expression by a geometric series of ratio 2/201.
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


def cut_probabilities(scale2, full=False):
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
        assert square[1] <= 50*S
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

    return (probabilities, tail, parameter) if full else probabilities


def price_comparison():
    """Compare zero prices to a specified vector or to every price vector."""
    def ratio_bound(beta, v, steps=None):
        t2 = beta**2*H**3/v
        moment = cut_moments(t2)
        # First argument is twice the coefficient of the rise.
        law = cut_probabilities(t2)
        top = moment(32, 64)
        base = moment(32, 32)
        if steps is None:
            return ratio(top, base)[1]
        # Pick a feasible incoming duration at each quarter-step of the
        # drop. No need for the rounded price thresholds to be exact.
        cuts = [0]+steps+[12]
        assert len(cuts) == 18 and sorted(cuts) == cuts
        denom = (0, 0)
        for i, p in enumerate(STEPS):
            if cuts[i] == cuts[i+1]:
                continue
            x = F(4142386, 2**29)*sum(steps[:i])
            discount = exp_negative(floor(x), ceil(x))
            tilted = times(moment(32, 2*p), discount)
            for mass in law(32, 2*p)[cuts[i]:cuts[i+1]]:
                denom = plus(denom, times(tilted, mass))
        return ratio(top, denom)[1]

    def check(beta, v, k, cap, shift, steps=None):
        bound = ratio_bound(beta, v, steps)
        assert bound < S*F(cap)
        d = beta*H*16*k*F(shift)
        assert F(cap) < sum(d**j/factorial(j) for j in range(12))
        print("Endpoint ratio in millionths at most", (bound*10**6+S-1)//S)

    check(F(".065"), F("1.005"), 3072, "1.03523", ".000092")
    check(F(25, 32), F("1.073"), 7, "1.67468", ".04963")
    check(F(25, 32), F("1.073"), 7, "1.52141", ".0404",
          [1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 11, 11])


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


# Optional second-order calculation. It uses the same enclosure routines.
D = 10**32
Q = 10**24
BINS = 12
DIFF = 2*BINS-1


def rounded(bounds):
    """Enclose a nonnegative quantity with absolute error 1/D."""
    lo, hi = bounds
    z = ((lo+hi)*D+S)//(2*S)
    assert 0 <= z <= 100*D
    assert (z-1)*S <= lo*D <= hi*D <= (z+1)*S
    return z


def observations(scale2):
    """Mass of each pair of differences of four binned observations."""
    rise, tail, parameter = cut_probabilities(scale2, full=True)
    block = 42
    width = 8*block
    assert 8*D**3 < 1 << width

    @cache
    def change(n):
        # exp(c*n/8).
        lo, hi = scale(parameter, abs(n), 8)
        value = exp_negative(lo, hi)
        return value if n <= 0 else ratio((S, S), value)

    @cache
    def middle(p, q):
        # For integer i,j, the joint mass D_cell>=i/4, Y>=j/4 equals the
        # Y tail at (i+j)/4 times exp(c*(p-q)*i/8), before normalisation.
        y = [tail(p, q, k) for k in range(DIFF)]
        cdf = [[times(y[i+j], change((p-q)*i)) for j in range(BINS)]+[(0, 0)]
               for i in range(BINS)]+[[(0, 0)]*(BINS+1)]
        out = total = 0
        for i in range(BINS):
            for j in range(BINS):
                mass = plus(plus(cdf[i][j], cdf[i+1][j+1]),
                            scale(plus(cdf[i+1][j], cdf[i][j+1]), -1))
                val = rounded(ratio(mass, y[0]))
                total += val
                out += val << (width*((BINS-1-i)*DIFF+BINS-1-j))
        assert total <= 2*D
        return out

    @cache
    def one(p, q, stride):
        vector = [rounded(a) for a in rise(p, q)]
        assert sum(vector) <= 2*D
        return sum(z << (width*i*stride) for i, z in enumerate(vector))

    @cache
    def joint(left, mid, right):
        # Multiplying the three packed polynomials is a two-dimensional
        # convolution. Coefficients are nonnegative and cannot carry.
        prod = middle(*mid)*one(*right[::-1], 1)*one(*left, DIFF)
        data = prod.to_bytes(DIFF**2*block, 'little')
        return [int.from_bytes(data[i:i+block], 'little')
                for i in range(0, len(data), block)]

    return joint


def filter_coefficients(tune):
    """All local coefficients have rational witnesses."""
    m, s, a, b = tune

    @cache
    def witness(x):
        k = round(1000*x/(1+sqrt(1-x*x)))
        assert abs(k) < 1000
        # H=1/sqrt(1-r^2), K=r/sqrt(1-r^2), with t=k/1000 and r=2t/(1+t^2).
        return 10**6+k*k, 2000*k, 10**6-k*k

    @cache
    def adjacent(u, w, diff):
        # The previous adjacent coefficient must be exactly the one
        # belonging to its own position in the same fibre.
        d = s*(1+a*(u+w-40))*(diff/4+b*(u-w-1))
        floor = m*(1+.048*(u+w-40))
        r = exp(-sqrt(floor*floor+d*d))
        return d, r, witness(r if u > M and w < 2*M else 0.)

    @cache
    def table(u, w):
        coeff = [[], [], []]
        depth = min(u-M, 2*M-w)
        assert depth >= 0
        for left in range(1-BINS, BINS):
            if depth >= 2:
                dl, rl, (hl, kl, sl) = adjacent(u-1, w+1, left)
            else:
                hl, kl, sl = witness(0.)
            for right in range(1-BINS, BINS):
                dr, rr, (hr, kr, sr) = adjacent(u, w, -right)
                corr = 0.
                if depth >= 2:
                    vl = (exp(dl)-rl)/sqrt(1-rl*rl)
                    vr = (exp(-dr)-rr)/sqrt(1-rr*rr)
                    # Smooth signed trial for the partial correlation.
                    num = .93*vl*vr-.06*rl*rr
                    den = vl*vl+vr*vr-.68*vl*vr+.235-.15*rl*rr
                    corr = min(.79, max(-.25, num/den))
                hc, kc, sc = witness(corr)
                terms = [(hr*hc, sr*sc), (kc*kl*sr-kr*hc*sl, sl*sr*sc),
                         (-kc*hl, sc*sl)]
                for idx, (num, den) in enumerate(terms):
                    assert abs(num) <= 3*den
                    coeff[idx].append(num*D//den)
        return coeff

    @cache
    def weights(u, w, z, x, y):
        return [a*b for a, b in zip(table(u, w)[x], table(u, z)[y])]

    return weights


def ar2_transitions(beta, v, z, tune):
    c2 = beta**2*H**3/v
    moment = cut_moments(c2)
    log_lo, log_hi = log_bounds(v)
    joint = observations(c2)
    weights = filter_coefficients(tune)
    assert 2*10**6*Q < D

    @cache
    def base(a, b, var4):
        avg = F(a+b, 2)
        cost = beta*(z*H*avg+H**3*(a**3+b**3)/12)-c2*var4/8
        rad = F(3, 2)*avg
        return exp_negative(floor(cost-rad*(v-1-log_lo)), ceil(cost-rad*(v-1-log_hi)))

    def cell(d, p, a):
        if d == 0:
            return p, a
        assert -2 <= d < a
        r = a-2*d if d > 0 else -p-2*d
        return -r, r

    @cache
    def local(index, x, y, p, q, a, b):
        l, r = cell(index+x, p, a)
        ll, rr = cell(index+y, q, b)
        return l+ll, r+rr

    @cache
    def integral(p, q, a, b, x, y, width, X, Y):
        cuts = S, S
        var4 = 0
        for j in range(-max(x, y), width-max(X, Y)):
            l, r = cell(j+x, p, a)
            ll, rr = cell(j+y, q, b)
            if j == -x or j == -y:
                cuts = times(cuts, moment(l+ll, r+rr))
            else:
                assert l+ll == -r-rr
                var4 += (r+rr)**2
        return rounded(times(cuts, base(a, b, var4)))

    # Identify the two orders of the same pair of paths. Keep all
    # outgoing transitions from a representative, including duplicates
    # of the target orbit.
    def state(u, e, f, x, y):
        return (u, e, f, x, y) if (e, x) <= (f, y) else (u, f, e, y, x)

    states = sorted({state(u, e, f, x, y) for u in STEPS
                     for e, f, x, y in product(range(3), repeat=4)
                     if M <= u-x <= u-x+e <= 2*M and M <= u-y <= u-y+f <= 2*M})
    idx = {s: i for i, s in enumerate(states)}
    boundary = [idx[u, 0, 0, 0, 0] for u in STEPS]
    start, middle, end = [[] for _ in STEPS], [[] for _ in states], [[] for _ in states]
    scale6 = D**6
    for i, (u, e, f, x, y) in enumerate(states):
        p, q = u-x+e, u-y+f
        for width, X, Y in product(STEPS, range(3), range(3)):
            j = idx.get(state(width, x, y, X, Y))
            if j is None:
                continue
            a, b = width-X+x, width-Y+y
            value = integral(p, q, a, b, x, y, width, X, Y)
            if i in boundary:
                start[u-M].append((j, (value*Q+D//2)//D))
            if j in boundary:
                end[i].append((width-M, (value*Q+D//2)//D))
            law = joint(*(local(s, x, y, p, q, a, b) for s in (-2, -1, 0)))
            coeff = weights(u, width-X, width-Y, x, y)
            dot = sum(m*n for m, n in zip(law, coeff))
            middle[i].append((j, (value*dot*Q+scale6//2)//scale6))
    assert len(states) == 669 and sum(map(len, middle)) == 89169
    assert all(len(row) <= 153 for mat in (start, middle, end) for row in mat)
    return start, middle, end, states


def apply2(matrix, vector):
    """Inputs are integer endpoints. The result has an extra factor Q."""
    out = []
    for row in matrix:
        lo = hi = 0
        for j, z in row:
            a, b = vector[j]
            products = a*(z-1), a*(z+1), b*(z-1), b*(z+1)
            lo += min(products)
            hi += max(products)
        out.append((lo, hi))
    return out


def seven_ar2():
    start, mid, end, _ = ar2_transitions(F(".85"), F("1.082"), F("1.28525"),
                                         (.15, .625, .031, .0175))
    u = [1000000, 1030793, 1063087, 1096977, 1132561, 1169949, 1209255,
         1250605, 1294132, 1339979, 1388304, 1439272, 1493066, 1549879,
         1609922, 1673424, 1740630]
    x = apply2(end, [(i, i) for i in u])
    for _ in range(5):
        x = apply2(mid, x)
    y = apply2(start, x)
    assert all(0 < a <= b < d*Q**7 for (a, b), d in zip(y, u))
    print("Order two, seven bins, ratio in millionths at most",
          max(-((-b*10**6)//(d*Q**7)) for (_, b), d in zip(y, u)), flush=True)


def scalar_seven(start, rows, states):
    """Scalar count test using all six movable cuts and the same matrix."""
    beta, v = F(".745"), F("1.069")
    probabilities, _, theta = cut_probabilities(beta**2*H**3/v, full=True)

    @cache
    def decay(n):
        # exp(-theta*n/8), theta = beta*h^(3/2)/sqrt(v)
        return exp_negative(*scale(theta, n, 8))

    def bound(z, gaps):
        # Successive thresholds on the binned drop.
        assert len(gaps) == 16 and sorted(gaps) == gaps and 0 <= gaps[0] <= gaps[-1] <= 11
        cuts = [0]+gaps+[12]
        level = [sum(gaps[:i]) for i in range(17)]
        dz = beta*H*(z-F("1.175"))
        factors = [exp_negative(floor(dz*u), ceil(dz*u)) for u in STEPS]

        def weigh(vector):
            return [multiply(a, factors[state[0]-M]) for a, state in zip(vector, states)]

        x = [(0, 0)]*len(states)
        for j, (u, e, f, X, Y) in enumerate(states):
            if X == Y == 0:
                n = level[u+e-M]+level[u+f-M]
                x[j] = ratio((S, S), decay(n))
        for _ in range(6):
            x = apply2(rows, weigh(x))
        x = weigh(x)
        total = (0, 0)
        for p, row in enumerate(start):
            if cuts[p] == cuts[p+1]:
                continue
            for j, value in row:
                u, e, f, X, Y = states[j]
                assert e == f == 0
                # On the first cell bin the drop by exchanging coefficients.
                law = probabilities(2*u-X-Y, 2*(p+M))
                mass = (0, 0)
                for t in law[cuts[p]:cuts[p+1]]:
                    mass = plus(mass, t)
                coef = times(mass, decay(2*level[p]))
                total = plus(total, multiply(multiply((value-1, value+1), coef), x[j]))
        # x carries a factor S. Multiplying an unscaled
        # interval by x with the usual divide-by-S operation removes it.
        assert 0 < total[0] <= total[1] < Q**7
        print("Scalar seven", z, "ratio in millionths at most",
              -((-total[1]*10**6)//Q**7), flush=True)

    bound(F("1.265"), [0]*16)
    bound(F("1.2455"), [5]*16)
    bound(F("1.2425"), [1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 11, 11])


def ar2_limit():
    start, rows, end, states = ar2_transitions(F(".745"), F("1.069"), F("1.175"),
                                              (.145, .55, .033, .016))
    scalar_seven(start, rows, states)
    norm = 49
    alpha = F("0.9993718043")
    eta = F(".99995")
    assert 0 < alpha < eta < 1 and (alpha*Q).denominator == 1
    assert all(sum(abs(a)+1 for _, a in row) <= norm*Q for row in rows+start)
    err = F(153, Q)*(7*norm**6+6*norm**5)
    # Integer powers of the packed signed rows. The absolute row norm
    # of every intermediate matrix is strictly less than half the radix.
    n = len(rows)
    block = (1+(Q*(norm+1))**8).bit_length()//8+1
    width = 8*block
    assert 2*(Q*(norm+1))**8 < 1 << width
    power = [sum(a << (width*j) for j, a in row)-(int(alpha*Q) << (width*i))
             for i, row in enumerate(rows)]
    for _ in range(6):
        power = [sum(a*power[j] for j, a in row) for row in rows]
    left = [sum(a*power[j] for j, a in row) for row in start]
    half = 1 << (width-1)
    offset = sum(half << (width*j) for j in range(n))

    def row_sum(z):
        data = (z+offset).to_bytes(n*block, 'little')
        return sum(abs(int.from_bytes(data[j:j+block], 'little')-half)
                   for j in range(0, len(data), block))

    residual = F(max(map(row_sum, power)), Q**7)+err
    print("Order two, residual in millionths at most", (residual*10**6).__ceil__())
    assert residual < F(".0005") < eta**6*(eta-alpha)
    u = [1000000, 1026721, 1054570, 1083609, 1113902, 1145519, 1178531,
         1213018, 1249062, 1286753, 1326183, 1367455, 1410676, 1455960,
         1503431, 1553220, 1605468]
    extra = F(153, Q)*(8*norm**7+7*norm**6)
    weighted = max((F(row_sum(z), Q**8)+extra)*10**6/r for z, r in zip(left, u))
    print("Order two, weighted residual in billionths at most",
          (weighted*10**9).__ceil__())
    assert weighted < F(".000007")
    # The row bound starts at t = 6 with exponent zero.
    assert 16*F(".000007") < F("4.65")*(eta-alpha)

    x = apply2(end, [(i, i) for i in u])
    for t in range(7):
        assert all(max(abs(a), abs(b)) <= 16*10**6*Q**(t+1)*eta**t for a, b in x)
        if t < 6:
            x = apply2(rows, x)
    y = apply2(start, x)
    assert all(0 < a <= b < F("4.65")*r*Q**8 for (a, b), r in zip(y, u))
    bound = F("4.65")*eta**56
    rate = F(".017")*F(".745")*64*F("1.9")
    assert bound < sum(rate**j/factorial(j) for j in range(8))
    print("Order two, all groups with at least 64 bins below 1.192", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from sys import argv
    if argv[1:] == ["--order-two"]:
        seven_ar2()
        ar2_limit()
        print("Second-order checks passed")
        raise SystemExit(0)
    if argv[1:]:
        raise SystemExit("usage: check-local-filter.py [--order-two]")
    price_comparison()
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
