"""Integer lower sums in knot-noise.md for 'Grouping paths by height barriers'
and the score contribution in 'Two increments at a common cut'.

Run with Python 3, no packages. Heights and times are in hundredths.
Every transition includes the destination cell width and has denominator D.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt

D = 10**18
EARLY, LATE = 48, 65
X = range(-200, EARLY)  # time 0.25
I = range(LATE, 250)   # times 0.48 and 1.48
Y = range(LATE, 400)   # times 0.52 and 1
Z = range(LATE, 600)   # time 2


def score_checks():
    """Check the uniform bounds for the three-bin comparison."""
    A = Q(19, 10)**3 / 12
    lo, hi = Q(261, 100), Q(262, 100)
    assert lo**2 < 12*A < hi**2
    w, m, s, a = Q(1, 4), Q(102, 100), Q(77, 100), Q(108, 100)
    budget = Q(2, 100)
    assert A*(m*m-1) > budget and m-w == s
    assert (1-s)*A*(a*a-1) > budget and s+a < 2
    gap = Q(LATE-EARLY, 100)
    assert gap**2 < A and (1-w)*gap**2 > budget
    cubic = 3*A*(m+m*m-3*w*(1-w)+s*(1+s/2)*(a*a-1))
    quadratic = budget*max(m, a/(1-s))
    K = ((a*(2*s+a))**2/(1-s) + (a*(m+a))**2/(1-m/2)
         + ((m-2*w)*m)**2)
    assert cubic < Q(288, 100) and quadratic < Q(10, 100)
    assert K < 46 and hi**2*budget*46 < Q(252, 100)**2
    L = Q(LATE, 100)
    assert lo*L > 4*L*L/9 and 3*lo*L+4*L*L/3 > Q(565, 100)


def up(x):
    return (x+D-1)//D


@lru_cache(None)
def kernel(t):
    # One height cell times the Gaussian density at distance k/100
    # is exp(-k^2/(200*t))/sqrt(200*pi*t). Bound pi on both sides.
    n = 200*t
    low = isqrt(D**2*10**6//(n*3141593))
    high = isqrt(D**2*10**6//(n*3141592))+1
    # Cubic and quadratic Taylor bounds at 1/n, then repeated squaring.
    den = 6*n**3
    p = den-6*n*n+3*n
    powers = [(D*(p-1)//den, (D*p+den-1)//den)]
    for _ in range(21):
        l, u = powers[-1]
        powers.append((l*l//D, up(u*u)))

    @lru_cache(None)
    def density(k):
        assert 0 <= k and k*k < 2**len(powers)
        l, u, j = low, high, k*k
        for a, b in powers:
            if j & 1:
                l, u = l*a//D, up(u*b)
            j >>= 1
            if not j:
                break
        return l, u

    return density


def step(i, j, time, barrier=None):
    """Uniform lower probability from cell i to cell j, optionally killed."""
    x, y = (0, 0) if i is None else (i, i+1)
    density = kernel(time)
    lower = density(max(abs(x-j-1), abs(y-j)))[0]
    if barrier is None:
        return lower
    # Both cells are on the same side. The closest reflected endpoints
    # give the largest density to subtract by the reflection principle.
    assert max(y, j+1) <= barrier or min(x, j) >= barrier
    dist = min(abs(x+j-2*barrier), abs(y+j+1-2*barrier))
    return max(0, lower-density(dist)[1])


def masses(X=X, I=I, Y=Y, Z=Z):
    early = [step(None, x, 25, EARLY) for x in X]

    def after_early(j, time):
        return sum(p*step(x, j, time) for x, p in zip(X, early))

    # No constraints between 0.25 and 1 in the larger event.
    side = sum(after_early(y, 75)*sum(step(y, z, 100, LATE) for z in Z)
               for y in Y)

    # For the smaller event, work backwards from 2 to 1.48 to 1.
    # Keep only paths with the cell at 1.48 below that at 0.48.
    tail = [sum(step(k, z, 52, LATE) for z in Z) for k in I]
    below = []
    for y in Y:
        partial = [0]
        for k, value in zip(I, tail):
            partial.append(partial[-1]+step(y, k, 48, LATE)*value)
        below.append(partial)
    # Given the cell at 0.52, sum over the cell at 1.
    middle = [[step(r, y, 48) for y in Y] for r in Y]
    assert I.start == Y.start and I.stop <= Y.stop and I.step == Y.step == 1
    table = []
    for idx, i in enumerate(I):
        from_start = after_early(i, 23)
        continuation = [row[idx] for row in below]
        by_r = [from_start*step(i, r, 4)*sum(a*b for a, b in zip(row, continuation))
                for r, row in zip(Y, middle)]
        # The cell at 0.52 must exceed the OTHER side's cell at 0.48.
        # I is an initial segment of Y.
        total = sum(by_r)
        row = []
        for j in range(len(I)):
            total -= by_r[j]
            row.append(total)
        table.append(row)
    both = sum(p*table[j][i] for i, row in enumerate(table)
               for j, p in enumerate(row))
    return Q(side**2, D**6), Q(both, D**12)


def check_small_grid():
    """Compare the grouped calculation with direct cell enumeration."""
    xs, cells, ys, zs = range(42, 45), range(90, 94), range(90, 97), range(115, 118)
    large, small = masses(xs, cells, ys, zs)
    side = sum(step(None, x, 25, EARLY)*step(x, y, 75)*step(y, z, 100, LATE)
               for x, y, z in product(xs, ys, zs))
    assert large == Q(side**2, D**6)
    bins = {}
    for x, i, r, y, k, z in product(xs, cells, ys, ys, cells, zs):
        if k < i:
            mass = (step(None, x, 25, EARLY)*step(x, i, 23)*step(i, r, 4)
                    * step(r, y, 48)*step(y, k, 48, LATE)*step(k, z, 52, LATE))
            bins[i, r] = bins.get((i, r), 0)+mass
    both = sum(p*q for (i, r), p in bins.items() for (j, s), q in bins.items()
               if i < s and j < r)
    assert both > 0 and small == Q(both, D**12)


# (level, early time, upper barrier, lower barrier, central width cap)
FIRST = 1, 23, 73, 130, 120
SECOND = 2, 32, 88, 175, 130


def level_score(row):
    """Exclude every cheap central triple on the taller barriers."""
    j, time, early, late, cap = row
    A, T = Q(6859, 12000), Q(2618, 1000)
    h, L, v, M = Q(time, 100), Q(late, 100), Q(j, 4), Q(cap, 100)
    assert T*T < 12*A
    gap = L-Q(early, 100)
    if gap**2 <= A:
        assert (1-h)*gap**2 > v
    else:
        # Lower bound 2*gap*sqrt(A)-A from the arithmetic-geometric mean.
        assert 4*gap**2*A > (v/(1-h)+A)**2
    assert A*M*(M**2-1) > v and M < 1+h

    def verify(s, length, a, c):
        # By symmetry s <= t. The second inner cut is t = length-s.
        sl, sh = s
        ll, lh = length
        al, ah = a
        cl, ch = c
        tl, th = max(sl, ll-sh), lh-sl
        if sl > th:
            return
        W = v-A*(ll*(ll**2-1)+(1-sh)*(al**2-1)+(1-th)*(cl**2-1))
        if W < 0:
            return
        gain = (4*L*L/(lh+ah+ch)+T*L*(ll+al+cl)
                - 3*A*(sh*ah*(sh+ah)+th*ch*(th+ch)-sl*tl*ll)
                - W*max(ah/(1-sh), ch/(1-th)))
        K = ((ah*(2*sh+ah))**2/(1-sh)+(ch*(2*th+ch))**2/(1-th)
             + (th-sl)**2*lh)
        if gain > 0 and gain**2 > 12*A*W*K:
            return
        args = [s, length, a, c]
        i = max(range(4), key=lambda i: args[i][1]-args[i][0])
        x, y = args[i]
        mid = (x+y)/2
        for interval in [(x, mid), (mid, y)]:
            args[i] = interval
            verify(*args)

    verify((h, M/2), (Q(1), M), (Q(1), Q(2)), (Q(1), Q(2)))


def level_masses(row):
    """Two independent halves and, at level one, a cheap unit lattice."""
    j, time, low, high, _ = row
    xs, hs = range(-200, low), range(-250, high+50)
    ys, zs = range(high, 450), range(high, 650)
    early = [step(None, x, time, low) for x in xs]
    half = [sum(p*step(x, h, 50-time) for x, p in zip(xs, early)) for h in hs]
    end = [sum(step(y, z, 200, high) for z in zs) for y in ys]
    side = sum(p*sum(step(h, y, 50)*q for y, q in zip(ys, end))
               for h, p in zip(hs, half))
    event = Q(side**2, D**8)
    if j != 1:
        return event, None
    # Insert time 1.5 and require each unit increment to have magnitude
    # <= 0.32. Allow one cell for the uncertainty at the two endpoints.
    ks = range(high, hs.stop+31)
    tail = [sum(step(k, z, 150, high) for z in zs) for k in ks]
    after = [[step(y, k, 50, high)*q for k, q in zip(ks, tail)] for y in ys]
    cheap = {}
    for h, p in zip(hs, half):
        if h+31 < ks.start:
            continue
        cheap[h] = p*sum(step(h, y, 50)*sum(row[max(0, h-31-ks.start):h+32-ks.start])
                         for y, row in zip(ys, after))
    both = sum(p*q for h, p in cheap.items() for k, q in cheap.items()
               if abs(h-k) <= 31)
    return event, Q(both, D**10)


def movable_mass(parameters):
    """Allow one of the cuts at +/-0.12. Group by minimum on both tails."""
    _, time, low, high, _ = parameters
    # Shift both halves up by z so the barriers stay fixed.
    rs, xs = range(-250, low), range(-200, low)
    hs, ys, end = range(-250, high+50), range(high, 450), range(high, 650)
    density = kernel(200)

    def band(y, t):
        # Minimum on [1,3] in [high,high+5), in hundredths.
        if min(y, t) < high+5:
            return step(y, t, 200, high)
        dist = y+t-2*high
        return max(0, density(dist+2-10)[0]-density(dist)[1])

    def before(source, target, after, duration, barrier=None):
        return [sum(step(x, y, duration, barrier)*q for y, q in zip(target, after))
                for x in source]

    def propagate(tail):
        at_half = before(hs, ys, tail, 50)
        at_early = before(xs, hs, at_half, 50-time)
        return before(rs, xs, at_early, time-12, low)

    one = propagate([sum(band(y, t) for t in end) for y in ys])
    rest = propagate([sum(step(y, t, 200, high+5) for t in end if t>=high+5)
                      if y>=high+5 else 0 for y in ys])
    # To specify the band for the minimum of both sides, include two
    # orders for band / above, and just one term for band / band.
    assert Q(262, 100)*Q(12, 100)**2 < Q(4, 100)
    total = 0
    for z in range(5, low, 5):
        start = [step(z, r, 12, low) for r in rs]
        for i, r in enumerate(rs):
            # Upper cell endpoints must sum to at most -4.
            total += start[i]*one[i]*sum(start[k]*(one[k]+2*rest[k])
                                         for k, t in enumerate(rs) if r+t+2 <= -4)
    return Q(total, D**10)


if __name__ == '__main__':
    score_checks()
    check_small_grid()
    large, small = masses()
    assert large > Q(13, 10000) and small > Q(1, 10**8)
    assert small/190 > Q(5, 10**11)
    print('Barrier event, lower bound in billionths:', large*10**9//1)
    print('With zero-increment cover, lower bound in trillionths:', small*10**12//1)
    print('Mean gain over G, lower bound in trillionths:', small*10**12//190)

    level_score(FIRST)
    level_score(SECOND)
    event, crossing = level_masses(FIRST)
    second, _ = level_masses(SECOND)
    assert event >= Q(155589, 10**9) and crossing >= Q(9936, 10**12)
    assert second >= Q(11506, 10**9)
    assert Q(32, 100)**2*2 == Q(2048, 10000)
    print('First level, lower bound in billionths:', event*10**9//1)
    print('First level crossed by score, lower bound in trillionths:', crossing*10**12//1)
    print('Second level, lower bound in billionths:', second*10**9//1)

    for parameters, bound in [(FIRST, 26344), (SECOND, 2064)]:
        extra = movable_mass(parameters)
        assert extra >= Q(bound, 10**9)
        print('Movable cut at level', parameters[0], 'in billionths', extra*10**9//1)
