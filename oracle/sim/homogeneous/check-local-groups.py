"""Integer lower sums in knot-noise.md for 'Grouping paths by height barriers'
and the score contributions in 'Two increments at a common cut'
and 'A single split can cross all 32 levels'.
For the stepped walls floats only propose rational multipliers.
Also check the arithmetic for the two shared bins in (SC).

Run with Python 3, no packages. Heights and times are in hundredths.
Every transition includes the destination cell width and has denominator D.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import copysign, isqrt, sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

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


# Level, short cutoff h, required height difference G, score height L,
# central width cap M, neighbour reach R, quadratic allowance C.
ROWS = [(1, 20, 56, 115, 119, 145, 6),
        (2, 31, 86, 145, 130, 182, 13),
        (3, 41, 123, 165, 140, 221, 23),
        (4, 49, 168, 185, 148, 249, 32)]


def level_score(row):
    """Rule out all eligible triples by a cut anywhere in [-h,h]."""
    j = row[0]
    A, T = Q(6859, 12000), Q(2618, 1000)
    h, G, L, M, R, C = (Q(n, 100) for n in row[1:])
    v, upper = Q(j, 4), Q(262, 100)
    assert T*T < 12*A < upper*upper
    assert upper*h*h <= 2*C
    assert R >= 1+h and (R-h >= 2 or (1-h)*A*((R-h)**2-1) >= v)
    if G**2 <= A:
        assert (1-h)*G**2 > v
    else:
        assert 4*G**2*A > (v/(1-h)+A)**2
    assert A*M*(M**2-1) > v and M < 1+h
    # n/2 + 4L/(nT) is increasing above n=3 here.
    limit = Q(19, 10)
    assert 8*L < 9*T and Q(3, 2)+4*L/(3*upper) >= limit

    def verify(s, length, a, c):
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
        ul, uh, wl, wh = sl+al, sh+ah, tl+cl, th+ch
        n = ll+al+cl
        gain = (4*L*L/(lh+ah+ch)+T*L*n
                - 3*A*(sh*ah*uh+th*ch*wh-sl*tl*ll)
                - W*max(ah/(1-sh), ch/(1-th))
                - max(0, 3*A*uh*wh-T*L)*max(uh-wl, wh-ul)**2/n)
        # Choose any one multiplier in [-limit,limit] for this box.
        # Minimise the quadratic at upper endpoints, then check both
        # extremes of each coefficient for that same multiplier.
        left, right = ah**2/(1-sh), ch**2/(1-th)
        g = (right*(wh+th)+lh*(th-sl)-left*(uh+sh))/(left+right+lh)
        g = min(limit, max(-limit, g))
        K = (left*max(abs(ul+sl+g), abs(uh+sh+g))**2
             + right*max(abs(wl+tl-g), abs(wh+th-g))**2
             + lh*max(abs(th-sl-g), abs(max(0, tl-sh)-g))**2)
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


# The two free Gaussian steps and one reflected step depend on either
# the difference or the sum of two height indices. Multiply the vectors
# as polynomials in base 2^80. Round each input down from D to 10^10.
def pack(values):
    digits = [v//10**8 for v in values]
    assert len(digits) <= 1500 and min(digits) >= 0 and max(digits) <= 10**10
    assert 1500*10**20 < 2**80 and D*100 == 10**20
    return int.from_bytes(b''.join(v.to_bytes(10, 'little') for v in digits), 'little')


def transfer(values, packed, start, count):
    """Convolution coefficients at start,...,start+count-1, scaled by D."""
    product = pack(values)*packed
    data = (product >> (80*start)) & ((1 << (80*count))-1)
    raw = data.to_bytes(10*count, 'little')
    return [int.from_bytes(raw[i:i+10], 'little')//100 for i in range(0, len(raw), 10)]


@lru_cache(None)
def free(t, xs, ys):
    phi = kernel(t)
    return pack([phi(abs(i)+1)[0] for i in range(ys.start-xs.stop+1, ys.stop-xs.start)])


def check_packing():
    # Different source and destination origins, no symmetry in the data.
    xs, ys = range(-13, -9), range(-12, -5)
    a = [D//k for k in (9, 4, 2, 7)]

    def rounded(x):
        return x//10**8

    expected = [sum(rounded(p)*rounded(step(x, y, 50)) for x, p in zip(xs, a))//100
                for y in ys]
    assert transfer(a, free(50, xs, ys), len(a)-1, len(ys)) == expected
    b = [D//(j+1) for j in range(10)]
    expected = [sum(rounded(p)*rounded(b[i+j]) for j, p in enumerate(a))//100
                for i in range(7)]
    assert transfer(a[::-1], pack(b), len(a)-1, 7) == expected


def stepped_score(row, walls, retain=False):
    """A different minimum height for each outer distance."""
    j, h, G, L, M, R, C = row
    assert all(i % 5 == 0 for i in (L, *(z for _, z in walls)))
    layers = [(R, L)] + walls
    assert all(r < s and x >= y > 0 for (r, x), (s, y) in zip(layers, walls))
    assert walls[-1][0] == 300
    layers = [(Q(r, 100), Q(x, 100)) for r, x in layers]
    h, G, M, R, C = (Q(i, 100) for i in (h, G, M, R, C))
    v = Q(j, 4)
    A, lo, hi = Q(6859, 12000), Q('2.6189'), Q('2.619')
    assert lo**2 < 12*A < hi**2 and hi*h*h <= 2*C
    assert R >= 1+h and A*M*(M**2-1) > v
    if not retain:
        assert M < 1+h and (R-h >= 2 or (1-h)*A*((R-h)**2-1) >= v)
        assert ((1-h)*G**2 > v if G**2 <= A else 4*G**2*A > (v/(1-h)+A)**2)

    def price(s, t, a, b, p, excess, cap, diff, value):
        # Only nominate multipliers here. A rational check must pass below.
        alpha, beta = a/(1-s), b/(1-t)
        for factor in (1, .7, 1.5, .5, 2, .3, 3, .15, 5, .07, .03):
            z = max(alpha, beta) + 6*factor/sqrt(max(1.e-9, excess))
            x = a*alpha/(z-alpha)
            y = b*beta/(z-beta)
            w = p/(z-1)
            den = x+y+w
            g = (y*(2*t+b)+w*(t-s)-x*(2*s+a)+2*diff/2.619)/den
            if abs(g) > cap:
                n = a+b+p
                g = (g*den+copysign(n*cap, g))/(den+n)
            # Avoid testing every losing proposal on a wide box.
            k = x*(2*s+a+g)**2 + y*(2*t+b-g)**2 + w*(t-s-g)**2
            if value + 2.619*g*diff - z*excess > 1.71*k:
                yield Q(round(1024*z), 1024), Q(round(1024*g), 1024)

    def passes(small, length, left, right):
        s, S = small
        p, P = length
        a, B = left
        b, D = right
        t, H = max(s, p-S), P-s
        if retain:
            H = min(H, 1-h)
        if t > H:
            return True
        W = v-A*(p*(p*p-1)+(1-S)*(a*a-1)+(1-H)*(b*b-1))
        if W < 0:
            return True
        u, U, w, V = s+a, S+B, t+b, H+D
        n, N = a+p+b, B+P+D
        x = next(val for end, val in layers if U <= end)
        y = next(val for end, val in layers if V <= end)
        m = (x+y)/2
        cap = (u*u+w*w+4*m/hi)/N
        value = 4*m*m/N + lo*m*n - 3*A*(S*B*U+H*D*V-s*t*p)
        value -= max(0, 3*A*U*V-lo*m)*max(U-w, V-u)**2/n
        for z, g in price(*map(float, (S, H, B, D, P, W, cap, x-y, value))):
            if z*(1-S) <= B or z*(1-H) <= D or z <= 1:
                continue
            k = (B**2*max(abs(u+s+g), abs(U+S+g))**2/(z*(1-S)-B)
                 + D**2*max(abs(w+t-g), abs(V+H-g))**2/(z*(1-H)-D)
                 + P*max(abs(H-s-g), abs(max(0, t-S)-g))**2/(z-1))
            slope = g*(x-y)
            gain = value+(lo if slope >= 0 else hi)*slope-z*W
            if gain > 3*A*(k+N*max(0, abs(g)-cap)**2):
                return True
        return False

    todo = [[(h, M/2), (Q(1), M), (Q(1), Q(2)), (Q(1), Q(2))]]
    while todo:
        box = todo.pop()
        if passes(*box):
            continue
        i = max(range(4), key=lambda i: box[i][1]-box[i][0])
        x, y = box[i]
        assert y-x > Q(1, 16384), (j, box)
        mid = (x+y)/2
        for span in ((x, mid), (mid, y)):
            todo.append(box[:i]+[span]+box[i+1:])


def rival_scores():
    """Dual bounds for the six rows of check-local-rivals.cpp."""
    for row, stairs in [
            ((1, 20, 56, 105, 119, 145, 6), [(160, 95), (180, 85), (200, 50), (300, 10)]),
            ((2, 31, 86, 125, 130, 182, 13), [(200, 95), (220, 70), (245, 35), (300, 15)]),
            ((3, 41, 123, 145, 140, 221, 23), [(250, 95), (300, 45)]),
            ((1, 16, 0, 115, 119, 145, 4), [(160, 105), (180, 95), (200, 60), (300, 20)]),
            ((2, 18, 0, 150, 130, 182, 5), [(200, 120), (220, 95), (245, 60), (300, 40)]),
            ((3, 18, 0, 175, 140, 221, 5), [(250, 125), (300, 75)])]:
        stepped_score(row, stairs, retain=not row[2])
        j, h, g, height, _, end, c = row
        print("Rival profile", int(not g), j, h, c, end, height,
              *(v for step in stairs for v in step))


@lru_cache(None)
def descending(steps):
    """From R to 3 stay above the step wall, optionally hitting its first five cells."""
    size = 780
    time, drop = steps[-1]
    phi = kernel(time)
    integral = [0]
    for i in range(size+drop+1):
        integral.append(integral[-1]+2*phi(i+1)[0])
    stay = integral[:size+drop]
    hit = [v if i < 5 else integral[i+1]-integral[i-4] for i, v in enumerate(stay)]
    for duration, old in reversed(steps[:-1]):
        assert 0 <= old <= drop
        g = kernel(duration)

        def difference(k):
            return max(0, g(k-10)[0]-g(k)[1])

        new, marked = [], []
        for x in range(size+old):
            total = part = 0
            for y in range(max(0, x-280), min(x+281, size+old)):
                u = y+drop-old
                keep = step(x, y, duration, 0)
                total += keep*stay[u]
                if x < 5 or y < 5:
                    part += keep*stay[u]
                else:
                    part += min(difference(x+y), difference(x+y+2))*stay[u]
                    part += step(x, y, duration, 5)*hit[u]
            new.append(total//D)
            marked.append(part//D)
        stay, hit, drop = new, marked, old
    return stay[drop:], hit[drop:]


def outer(R, shift, band, unit=False, stairs=()):
    """Subtract m, the lower endpoint of the minimum cell on [1,R].
    On [R,3] stay above -shift minus any step drop, optionally visiting
    the five cells above this boundary.
    """
    width = 400
    tail = descending(stairs or ((300-R, 0),))[int(band)][shift:shift+width]
    assert len(tail) == width

    # The earlier minimum must be in [0,5). Above the band the density
    # depends on x+y. Reverse the input to use sums instead of differences.
    g = kernel(R-100)

    def diff(k):
        return max(0, g(k-10)[0]-g(k)[1])

    reflected = pack([0]*10 + [min(diff(i), diff(i+2)) for i in range(10, 2*width)])
    one = [0]*5 + transfer(tail[:4:-1], reflected, width+4, width-5)
    for i in range(width):
        # If either endpoint is in the band, survival above zero suffices.
        part = sum(step(i, j, R-100, 0)*tail[j] for j in range(width if i < 5 else 5))
        one[i] += part//D
    if unit:
        return one
    return transfer(one, free(50, range(width), range(-650, 350)), width-1, 1000)


def score_mass(row, unit=False, walls=()):
    j, h, G, L, _, R, C = row
    stairs = tuple((r-l, L-m) for (l, _), (r, m) in zip([(R, L)]+list(walls), walls))
    heights = range(5*(G//5+1), 351, 5)
    xs, ys = range(-250, 350), range(-300, 400)
    assert ys.start-heights[-1] >= -650 and ys.stop-heights.start <= 350
    if unit:
        ys = range(0, 750)
    mid = free((100 if unit else 50)-h, xs, ys)

    @lru_cache(None)
    def far(shift, band):
        return outer(R, shift, band, unit, stairs)

    @lru_cache(160)
    def early(m, z, event):
        top, floor = m-G, -z-C
        phi = kernel(h)

        def weight(x):
            if x >= top:
                return 0
            basic = step(None, x, h, top)
            if event == 'all':
                return basic
            if event == 'avoid':
                return max(0, basic-phi(x-2*floor)[1]) if x >= floor else 0
            assert event == 'dip'
            if x < floor:
                return basic
            # Visit the lower level, excluding visits to both in either order.
            span = 2*(top-floor)
            return max(0, phi(x+1-2*floor)[0]-phi(span+x)[1]-phi(span-x-1)[1])

        return transfer([weight(x) for x in xs], mid, len(xs)-1, len(ys))

    def sides(z, event):
        # Group by the cell at time 1/2 or 1. Separate attaining the minimum band
        # on [1,3] from staying above it. For z=0 only survival matters.
        hit, above = [0]*len(ys), [0]*len(ys)
        for m in heights:
            if m < L-z:
                continue
            s = early(m, 0 if event == 'all' else z, event)

            def add(target, shift, band=False):
                f = far(shift, band)
                if unit:
                    for i, p in enumerate(f):
                        target[m+i] += s[m+i]*p
                else:
                    for i, y in enumerate(ys):
                        target[i] += s[i]*f[y-m+650]

            # If m=L-z this half already reached the band before R.
            shift = m-L+z
            if z == 0 or shift == 0:
                add(hit, shift)
            else:
                add(hit, shift, True)
                add(above, shift-5)
        return hit, above

    def match(left, right):
        # The two heights at the grouping time must differ by less than sqrt(v).
        gap = isqrt(2500*j)
        prefix = [0]
        for p in right:
            prefix.append(prefix[-1]+p)
        return sum(p*(prefix[min(i+gap, len(ys))]-prefix[max(i-gap+1, 0)])
                   for i, p in enumerate(left))

    static, _ = sides(0, 'all')
    base = match(static, static)
    total = base
    for z in range(5, L+5, 5):
        # Left dips, or right dips and left avoids. The tail band must
        # be attained on the first side, the second side or both.
        first, second = sides(z, 'dip')
        for event in ['all', 'avoid']:
            u, v = sides(z, event)
            total += match(first, u)+match(first, v)+match(second, u)
    return Q(base, D**4), Q(total, D**4)


def crossing_mass():
    """A cheap unit lattice passes every three-to-three test at level one."""
    _, time, gap, high, *_ = ROWS[0]
    low = high-gap
    xs, hs = range(-200, low), range(-250, high+50)
    ys, zs = range(high, 450), range(high, 650)
    early = [step(None, x, time, low) for x in xs]
    half = [sum(p*step(x, h, 50-time) for x, p in zip(xs, early)) for h in hs]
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
    return Q(both, D**10)


def shared_cut_checks():
    """Check the loss margins in (SC) with rational arithmetic."""
    d = Q('1.9')
    lo, hi = Q('2.6189'), Q('2.619')
    A = d**3/12
    assert lo**2 < d**3 < hi**2 and A < Q('.572')
    assert 2*Q('.36')**2 < Q('.25')+Q('.011')
    cut = Q('.7')
    assert (lo+Q('1.5'))**2 > 4*cut*(hi+Q('1.5'))+4*cut**2
    assert 2*(hi+Q('.01')) < 5*lo
    assert Q('.011') - 5*Q('.01')**2 > Q('.01')
    w = Q('1.05')
    for row in [('1.5', '.36', '.1368', '.137', '.021097'),
                ('.01', '.7', '.065', '.066', '.028014')]:
        delta, q, low, high, saving = map(Q, row)
        assert 0 < delta < lo/2+q
        assert low < (w-1)*(lo/2+delta/w) < (w-1)*(hi/2+delta/w) < high
        assert 2*q*low-high**2-Q('.572')*(w*w-1) == saving > Q('.011')+Q('.01')

    # The wider separation at the equal-bin benchmark.
    p, delta, w = Q('2.37'), Q('.1'), Q('1.4')
    q = p-lo/2
    error = (5*q*q+2*q*(hi+delta))*(delta/p)**2
    assert d*d/12+(2*(p-hi/2)**2-error)/(2*d) > Q('.886')
    assert p-delta+delta/w > hi*w/2
    assert (A*(1+w*w)+q*q+(p-delta+delta/w-lo*w/2)**2)/(2*d) < Q('.81')


def plateau_score(v, L):
    """One cut at zero beats all affordable central triples."""
    low, high = Q('2.618'), Q('2.619')
    assert low**2 < Q('6.859') < high**2
    assert Q('.571') < Q('6.859')/12 < Q('1.715')/3

    def wins(early, box):
        # Lower and upper endpoints. By reflection s <= p-s = t.
        (s, S), (p, P), (a, A), (c, C) = box
        if 2*s > P:
            return True
        t, T = max(p-S, p/2), P-s
        overlap = s + min(1, t)
        left, right = S+A, T+C
        room = v - Q('.571')*(overlap*(p*p-1) + (1-S)*(a*a-1) + max(1-T, 0)*(c*c-1))
        if room < 0:
            return True
        gain = L*L*(1/left+1/right) + low*(a+p+c)*L
        gain -= Q('1.715')*(S*A*left+T*C*right-s*t*p)
        gain -= 2*(max(0, high*S-2*L/left)+max(0, high*T-2*L/right))
        if not early:
            return gain > 4*(1/p+1/a+1/c)
        gain -= max(A/(1-S), P/overlap)*room + 4/c
        return gain > 0 and gain**2*overlap > (high*(P+A)*P)**2*room

    for early in (True, False):
        s = (Q(0), Q(1, 2)) if early else (Q(1, 2), Q(1))
        todo = [[s] + [(Q(1), Q(2))]*3]
        while todo:
            box = todo.pop()
            if wins(early, box):
                continue
            i = max(range(4), key=lambda i: box[i][1]-box[i][0])
            x, y = box[i]
            assert y-x > Q(1, 256), (v, L, box)
            mid = (x+y)/2
            for span in ((x, mid), (mid, y)):
                todo.append(box[:i]+[span]+box[i+1:])


def plateau_mass(L):
    """A common band of width .32 for four observed heights."""
    scale = 10**50

    def lower(x):
        val = (1-x/65536)*scale//1
        assert val > 0
        for _ in range(16):
            val = val*val//scale
        return Q(val, scale)

    # Lower bounds for the first sine term and upper bounds for the tail.
    assert Q('1.233') < Q('3.14159')**2/8 < Q('3.14160')**2/8 < Q('1.234')
    assert lower(Q('1.234')) > Q('.29') and lower(Q('3.085')) > Q('.045')
    assert (1+Q('4.932')/1024)**1024 > 125
    assert (1+Q('6.165')/1024)**1024 > 300
    assert (1+Q('12')/1024)**1024 > 10000
    assert Q('.29')-4*Q('.008')/(1-Q('.01')) > Q('.25')
    assert 4/Q('3.14160')*(Q('.045')-Q('.0001')/(1-Q('.01'))) > Q('.05')
    assert Q('.56')**2*Q('3.14160') < 1
    x, y = [], []
    for i in range(100):
        h = Q(i, 100)
        sine = min(Q('1.4')*h, Q('.4')+Q('.6')*h)
        x.append(Q('.56')*lower((L+h+Q('.01'))**2)*sine/100)
        y.append(sine*sine/100)

    def both(a, b):
        return (sum(x[a:b], Q(0))*sum(y[a:b])/80)**2

    return sum(both(i, i+32)-both(i+1, i+32) for i in range(100))


if __name__ == '__main__':
    for j, height, digits, minimum in ((7, 27, 18, 308), (8, 29, 19, 234),
                                        (16, 37, 24, 180), (32, 48, 33, 335)):
        L = Q(height, 10)
        plateau_score(Q(j, 4), L)
        bound = plateau_mass(L)
        assert isinstance(bound, Q) and bound*10**digits > minimum
        print('Plateau crossing up to level, digits, lower bound:',
              j, digits, bound*10**digits//1)
    rival_scores()
    shared_cut_checks()
    score_checks()
    check_small_grid()
    large, small = masses()
    assert large > Q(13, 10000) and small > Q(1, 10**8)
    assert small/190 > Q(5, 10**11)
    print('Barrier event, lower bound in billionths:', large*10**9//1)
    print('With zero-increment cover, lower bound in trillionths:', small*10**12//1)
    print('Mean gain over G, lower bound in trillionths:', small*10**12//190)

    check_packing()
    bounds = [(302553, 634284), (57317, 103937), (4085, 5338), (39, 41)]
    assert len(ROWS) == len(bounds)
    for row, (base, total) in zip(ROWS, bounds):
        level_score(row)
        fixed, combined = score_mass(row)
        assert fixed >= Q(base, 10**9) and combined >= Q(total, 10**9)
        print('Level, cut at zero, full interval in billionths:',
              row[0], fixed*10**9//1, combined*10**9//1)
    unit_bounds = [(367267, 749035), (67943, 121200), (4671, 6094)]
    for row, (base, total) in zip(ROWS, unit_bounds):
        fixed, combined = score_mass(row, unit=True)
        assert fixed >= Q(base, 10**9) and combined >= Q(total, 10**9)
        print('At one, level, cut at zero, full interval in billionths:',
              row[0], fixed*10**9//1, combined*10**9//1)
    for row, walls in [
            ((1, 20, 56, 105, 119, 145, 6), [(160, 95), (180, 85), (200, 50), (300, 10)]),
            ((2, 31, 86, 130, 130, 182, 13), [(200, 100), (220, 75), (245, 40), (300, 20)]),
            ((3, 41, 123, 150, 140, 221, 23), [(250, 100), (300, 50)])]:
        stepped_score(row, walls)
        fixed, combined = score_mass(row, unit=True, walls=walls)
        assert fixed > 0 and combined >= fixed
        print('Descending walls, level, fixed, interval in billionths:',
              row[0], fixed*10**9//1, combined*10**9//1)
    assert 188597301+sum(t for _, t in bounds) == 189340901

    crossing = crossing_mass()
    assert crossing >= Q(25257, 10**12)
    assert Q(32, 100)**2*2 == Q(2048, 10000)
    print('First level crossed by score, lower bound in trillionths:', crossing*10**12//1)
