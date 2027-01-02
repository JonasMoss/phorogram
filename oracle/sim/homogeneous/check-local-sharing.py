"""Bounds for 'Sharing two bins between neighbouring triples'
and 'Two increments at a common cut'.

Check the geometry at both signs of the mark, then integrate Brownian
paths using killed transition densities. All decisions use integers or rationals.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Time and height in thousandths. Each row gives the end time and the
# constant lower and upper walls since the previous row. Before time 2
# the strip moves with slope 1.4. After 1020 we use only lower walls
# until 1499. At time 1020 there is a separate endpoint constraint.
walls = [
    (3, 150, 800), (6, 200, 800), (12, 240, 800), (20, 300, 800),
    (430, 300, 1600), (498, -230, 1600), (660, -230, 600),
    (780, -560, 600), (880, -560, 80), (930, -560, -40),
    (960, -560, -120), (980, -560, -215), (988, -440, -215),
    (994, -440, -274), (997, -440, -315), (1001, -440, -365),
    (1002, -455, -365), (1020, None, None), (1110, -160, None),
    (1499, 120, None), (3230, 1800, 3600),
]
ends = {2: (150, 300), 1002: (-455, -440), 1020: (-80, 80)}


def geometry():
    d, eps, h = map(Q, ('1.9', '.001', '.002'))
    A = d**3/12
    lo, hi = Q('2.6189'), Q('2.619')
    assert lo**2 < 12*A < hi**2
    assert Q(1, 2)-eps >= Q('.499') and Q('1.21')-Q('.78') <= Q('.43')
    assert Q('.30') >= Q('1.4')*Q('.21')
    assert Q('.23') < lo*Q('.43')**2/2 and Q('.56') < lo*Q('.66')**2/2
    assert Q('.571') < A < Q('.572') and Q('.756')**2 < A
    c, L, w = 1+h, 2+h, Q('1.02')
    # One list. The overlap of its middle bin is at least 1-eps.
    budget = Q('.26')
    assert (1-eps)*A*(Q('1.21')**2-1) > budget
    assert (1-eps)*Q('.515')**2 > budget
    assert Q('.515')**2 < A
    # Columns are the upper x, maximum U(x), minimum U(t).
    for row in [('.78', '.6', None), ('.88', '.08', '.30'), ('.93', '-.04', '.30'),
                ('.96', '-.12', '.30'), ('.988', '-.215', '.30'),
                ('.994', '-.274', '.24'), ('.997', '-.315', '.20'), ('1', '-.365', '.15')]:
        x, M, m = row
        x, M = Q(x), Q(M)
        neighbour = max(0, 1-eps-x)*(2*Q('.756')*(Q('1.8')-M)-A)
        gap = min(Q('.515'), Q(m)-M) if m else 0
        assert neighbour+(1-eps)*gap**2 > budget
    # Moving t to the minimum when x >= 1.
    assert Q('.52')**2*(1-eps) > budget
    assert Q('.58')**2*(1-eps-Q('.21')) > budget
    assert (1-eps-Q('.21'))*A*(Q('1.26')**2-1) > budget
    assert lo > Q('.52')+Q('.58')
    assert hi*(3*Q('.21')+Q('1.26')-1)/2+Q('.52')+Q('.58') < Q('2.8')
    # Both bins now have overlap >= 1-eps-h. Move each outer cut to c.
    weight = 1-eps-h
    assert weight*A*(Q('1.21')**2-1) > budget
    assert weight*Q('.52')**2 > budget
    assert Q('.8')+Q('1.21')*Q('.52') < Q('1.8')
    for length in (1, 2):
        assert hi*((Q('1.21')+length)/2-1)+Q('.52')+Q('3.965')/length < 5
    for z, low in [(w, '-.365'), (Q('1.11'), '-.16'), (Q('1.22'), '.12')]:
        assert 2*(Q(low)+Q('.44')) > 5*(z-c)
    assert 2*weight*Q('.365')**2 > budget

    # Two lists. Heights at L, r, c, w and y for the left test.
    assert lo*L**2/2+Q('1.8') > Q('7.04')
    assert hi*L**2/2+Q('3.6') < Q('8.86')
    assert lo*(2-w)**2/2-Q('.455') > Q('.80')
    assert hi*c**2/2-Q('.365') < Q('.96')
    assert hi*c**2/2-Q('.44') < Q('.875')
    assert lo*w**2/2-Q('.08') > Q('1.26') and hi*w**2/2+Q('.08') < Q('1.45')
    assert hi*(w-1)**2/2+Q('.8') < Q('.81')
    assert (Q('7.04')-Q('.96'))/(L-(2-w)) > 2*hi*c
    assert Q('1.4')*(2*(Q('.80')+Q('1.26'))-2*Q('.81'))/Q('1.022') > Q('1.45')**2
    assert (1+eps)*(A*(c*c+w*w-2)+Q('.455')**2+Q('.08')**2) < Q('.24')

    # A two-bin split lies at -r, where h <= r <= 2-w, unless one
    # bin can be split further. Bound the difference by a tangent in Z.
    Z, P, D = Q('7.04'), Q('.875'), Q('1.26')
    for j in range(2, 980):
        a, b = Q(j, 1000), Q(j+1, 1000)
        J = max(0, lo*a*a/2-Q('.56'))
        gap = (Z-P)**2+P**2/c+D**2/w-(Z-J)**2/(L-b)-(D-J)**2/(w+a)
        slope = 2*(Z-P-(Z-J)/(L-b))
        assert gap+min(0, slope)*(Q('8.86')-Z) > 0


# Heights on the grid have unit 1/1000. In these units the elapsed
# variance on a panel is tau = 1000 times the difference in time indices.
S = 10**60


@lru_cache(None)
def decay(a, b):
    """Enclose S exp(-a/b) for nonnegative a/b."""
    n = 1 << 22
    assert 0 <= a <= b*n
    low = S-(S*a+b*n-1)//(b*n)
    high = (S*b*n+a+b*n-1)//(a+b*n)
    for _ in range(22):
        low = low*low//S
        high = (high*high+S-1)//S
    return low, high


@lru_cache(None)
def free(tau, distance):
    density = isqrt(S*S*10**6//(6283186*tau))
    return density*decay(distance**2, 2*tau)[0]//S


def mass(tau, lo, hi, *, shortest=None):
    """Lower cell mass for any elapsed variance in [shortest, tau]."""
    if shortest is None:
        shortest = tau
    assert 0 < shortest <= tau
    if lo is not None and hi is not None and 100*shortest >= 16*(hi-lo)**2:
        width = hi-lo
        # Keep two sine terms. Bound the rest relative to the first.
        lead = decay(3141593**2*tau, 2*10**12*width**2)[0]
        low = decay(3*3141593**2*tau, 2*10**12*width**2)[0]
        high = decay(3*3141592**2*shortest, 2*10**12*width**2)[1]
        err = 10*decay(8*3141592**2*shortest, 2*10**12*width**2)[1]
        assert 4*high+err < S

        @lru_cache(None)
        def shape(cell):
            u = min(cell[0]-lo, hi-cell[1])
            assert u >= 0
            sine = 3*u*width**2-4*u**3

            # Bounds on width^2 cos(pi r) at the cell endpoints.
            def cosine(v):
                if 2*v <= width:
                    return width*(width-2*v), width**2-4*v**2
                return 4*(width-v)**2-width**2, width*(width-2*v)

            return sine, cosine(cell[1]-lo)[0], cosine(cell[0]-lo)[1]

        def spectral(x, y):
            sx, a, b = shape(x)
            sy, c, d = shape(y)
            q = min(a*c, a*d, b*c, b*d)
            factor = S-err+4*q*(low if q >= 0 else high)//width**4
            return 2*(y[1]-y[0])*lead*factor*sx*sy//(S*width**7)

        return spectral

    def reflected(x, y):
        distance = max(abs(x[0]-y[1]), abs(x[1]-y[0]))
        k = free(tau, distance)
        if shortest < tau:
            k = min(k, free(shortest, distance))
        keep = S
        if lo is not None:
            keep -= decay(2*(x[0]-lo)*(y[0]-lo), tau)[1]
        if hi is not None:
            keep -= decay(2*(hi-x[1])*(hi-y[1]), tau)[1]
        return (y[1]-y[0])*k*max(0, keep)//S

    return reflected


def cells(t, ranges):
    # Retain a finite set of end heights, inside both neighbouring walls.
    low, high = ends.get(t, (-600, 3600))
    for a, b in ranges:
        if a is not None:
            low = max(low, a)
        if b is not None:
            high = min(high, b)
    step = max(1, (high-low)//90)
    return [(i, min(i+step, high)) for i in range(low, high, step)]


def derivative():
    # Entrance density on the first .002 units, at 150..300 thousandths.
    # Removing paths hitting the top costs at most 1% (see the note).
    assert decay(40, 1)[1]*10**16 < S and decay(23, 1)[0]*10**11 > S
    # .99 * 2*(a/1000 - 1.4*.002)/.002 = 99*(10*a-28)/1000
    grid = cells(2, [])
    weights = [(b-a)*free(2000, b)*(10*a-28)*99//1000 for a, b in grid]
    start = 2
    for i, (t, lo, hi) in enumerate(walls):
        dest = cells(t, [(a, b) for _, a, b in walls[i:i+2]])
        step = mass(1000*(t-start), lo, hi)
        weights = [sum(p*step(x, y) for x, p in zip(grid, weights))//S for y in dest]
        start, grid = t, dest
        assert grid and sum(weights) > 0
        decay.cache_clear()
    return sum(weights)


def second_triple():
    """Arithmetic of (D2), including a possible stop at either strip."""
    eps, eta = Q(2, 10**7), Q(5, 10**6)
    c, reach = Q('1.98'), Q('1.96')
    lo, hi, T2 = Q('2.618'), Q('2.619'), Q('1.9')**3
    assert lo**2 < T2 < hi**2 and T2/12 > Q('.571')
    assert 5*(4*eps+4*eps**2) < eta < (2-c)**2/32
    assert 2*(hi/2-1+2*eps)**2 < Q('.24')

    # The nearest triple bounds t from above. Since h >= 2-t-c,
    # the small-h case contradicts its own improved bound on t.
    def mark(h):
        return (h+2-c+16*eta)/31

    small = Q('.015')
    assert mark(4-c) < Q('.07')
    assert mark(small) < Q('.002') < 2-c-small
    assert mark(small) < Q('.08')*small and Q(1, 31) < Q('.08')
    assert reach+2 < 4 and 3-c > 1
    assert (c-reach)*(2-c)/32 > eta
    assert 4/c < Q('2.1')
    assert (c-reach)*small*(Q(1, 32)-Q('2.1')*Q('.07')*Q('.08')) > eta

    # Two long bins. The linear term in t dominates the negative square.
    assert (hi-1)*Q('.07') < 1
    # Even at distance 1.50 the tube stays above the dip in (D1).
    assert Q('1.5')-hi*Q('1.5')**2/2-eps > Q('-1.5')
    noise = lo*reach/2-1-2*eps
    assert noise > 0 and 2*(Q('.571')*(reach**2-1)+noise**2) > Q('8.14')
    assert 6*(1+6*hi)**2 < 1800
    assert 1800+12*(Q(22, 7)**2)/(8*eps**2) < 4*10**14


# One-sided dip (D1). Times, widths and Brownian heights are in
# thousandths. Score differences below are rounded down in billionths.
DIP = 1500


def min_product(x, lo, hi):
    return x*(lo if x >= 0 else hi)


def min_square_change(num, lo, hi):
    """Lower bound for a signed difference of squares over one width."""
    return num*10**6//(hi if num >= 0 else lo)


def dip_box(case, mode, box):
    """Check all cut widths in a box. Return False to bisect further."""
    (p, P), (e, E), (f, F), (b, B) = box
    # Capitals bound widths from above. The second old width is e+f.
    a, A = max(1000, e+f), min(2000, E+F)
    if a > A:
        return True
    e, E = max(e, a-F), min(E, A-f)
    f, F = max(f, a-E), min(F, A-e)
    if mode == 'merge':
        if b+f > 2000:
            return True
        B = min(B, 2000-f)
    if mode == 'three':
        if B+F < 2000:
            return True
        b = max(b, 2000-F)

    # x=u-e, z=u+f. Case names specify the left endpoint m of
    # the triple and which wall is available for its internal cuts.
    xmin, xmax = max(0, 1210-E), 1500-e
    if case == 'outer':
        xmin = max(xmin, p)                  # m >= 0
        weight = 1000-(xmax-p)
        if 571*(p*p-10**6)*weight > 260*10**9:
            return True
        h = isqrt(260*10**6//weight)+1
        start = -140
    else:
        xmax = min(xmax, P)                  # m <= 0
        if case == 'late':
            xmin = max(xmin, 1000)
            start = -270
        elif case == 'gap':
            if 1210+f > 1700:
                return True
            xmax = min(xmax, 1700-a)
            start = -160
        else:
            if 1500+F < 1700:
                return True
            xmax = min(xmax, 1000)
            start = -400
        weight = max(0, 1000-xmax)
        left = 260*10**6-571*(p*p-10**6)
        if 1000*left < 571*(a*a-10**6)*weight:
            return True
        h = min(510, isqrt((left*P*P)//10**9)+1)
        if case == 'gap':
            d = (left+weight-1)//weight
            jump = isqrt(d+max(0, d-571000)**2//(4*571000))+1
    if xmin > xmax:
        return True

    # Cubic difference before multiplying by A=d^3/12.
    cubic = 3*(a*e*f-P*E*(P+E))
    if mode == 'merge':
        cubic -= 3*B*F*(B+F)
    elif mode == 'three':
        cubic += 3*(b-1000)*(1000-F)*(b+F)
    bias = cubic*6859//12000

    def wins(linear, squares):
        return bias+min_product(linear, 26189, 26190)//10+squares > 0

    # h is the cap on |H-X|. First take the endpoints of H-X,
    # then replace (H+D)^2 by a tangent at the lowest H.
    D = DIP
    for dh in (-h, h):
        shift = dh if case in ('outer', 'late') else 0
        low = start-shift
        tangent = D+low+dh
        assert tangent > 0
        for x in (low, 1500-shift):
            H = x+dh
            squares = (2*(D+H)-tangent)*tangent*10**6//(P+E)
            squares -= (dh*dh*10**6+p-1)//p
            if case == 'gap':
                heights = (x-jump, x+jump)
            else:
                after_two = (1210+f >= 2000 or case in ('outer', 'late')) and mode != 'move'
                heights = (-350 if after_two else (-1500 if mode == 'move' else -760), 1500)
            for z in heights:
                if mode == 'move':
                    linear = min_product(D+x, p+a, P+A)+min_product(z-H, e, E)
                    noise = squares+min_square_change((D+x)*(D-x+2*z), a, A)
                    if not wins(linear, noise):
                        return False
                    continue
                common = (min_product(D+x, p, P)+min_product(x, f, F)
                          +min_product(D-dh, e, E)+min_product(z, a, A))
                noise = squares+min_square_change(-(z-x)**2, a, A)
                for r in (-1500, 2600 if mode == 'three' else 1500):
                    if mode == 'three':
                        linear = (common+min_product(z, b, B)+min_product(r, 1000-F, 1000-f)
                                  +1000*D-420*(B+F))
                        # Allow for the quadratic minimum below J = .42.
                        loss = max(0, D+420+max(0, 420-r)-2618)**2*1000
                        tail = -loss+(D+420)**2*1000+min_square_change((r-420)**2-(r-z)**2, b, B)
                    else:
                        linear = common+min_product(z+D, b, B)+min_product(D-r, f, F)
                        tail = ((r+D)**2*10**6//min(2000, B+F)
                                +min_square_change(-(z-r)**2, b, B))
                    if not wins(linear, noise+tail):
                        return False
    return True


def dip_geometry():
    lo, hi = Q('2.6189'), Q('2.619')
    v, A = Q('.26'), Q('1.9')**3/12
    assert lo**2 < 12*A < hi**2 and A > Q('.571')
    assert A*(Q('1.21')**2-1) > v
    assert A*(Q('1.39')**2-1)/2 > v
    assert 2*v < A and v < Q('.51')**2

    assert Q(DIP, 1000) > Q('.27')+Q('.73') and 2*v < Q('.73')**2
    for case in ('early', 'late', 'gap', 'outer'):
        for mode in ('move', 'merge', 'three'):
            stack = [((1000, 1390 if case == 'outer' else 1210), (0, 1500),
                      (1000, 2000) if mode == 'move' else (0, 1000),
                      (0, 0) if mode == 'move' else (1000, 2000))]
            while stack:
                box = stack.pop()
                if dip_box(case, mode, box):
                    continue
                i = max(range(4), key=lambda j: box[j][1]-box[j][0])
                a, b = box[i]
                assert b-a > 1, (case, mode, box)
                mid = (a+b)//2
                for part in ((a, mid), (mid, b)):
                    stack.append(box[:i]+(part,)+box[i+1:])


# Shifted unit lattice. Heights relative to the mark, in thousandths.
# Columns give the band upper edge at distance 1 and lower walls
# from .20 to .70 and from .70 to 1. The first band starts at -.40.
BANDS = [
    (-350, -410, -400), (-300, -375, -395), (-250, -335, -360),
    (-200, -300, -325), (-150, -265, -290), (-100, -235, -260),
    (-50, -200, -225), (0, -170, -195), (50, -140, -165),
    (100, -110, -135), (150, -80, -105), (200, -55, -75),
    (250, -30, -40), (300, -5, -5), (350, 20, 25),
    (400, 40, 60), (450, 65, 90),
]


def unit_lattice():
    def clamp(x, lo, hi):
        return min(hi, max(lo, x))

    lo, hi = Q('2.6189'), Q('2.619')
    assert lo**2 < Q('1.9')**3 < hi**2 and 1309 < 500*lo < 500*hi < 1310
    assert 909 < 500*lo-400 and 500*hi+450 < 1760
    assert 4886 < 2000*lo-350 and 2000*hi+1500 < 6740
    for end, low, late in BANDS:
        R = 1310+end
        assert 2*R < 4886
        for i in range(0, 1000, 2):
            j = i+2
            for J in ((0 if i < 200 else low if i < 700 else late)+1309*i*i//10**6,
                      1500+(1310*j*j+999999)//10**6):
                # The two convex quadratics in P and Z separate.
                P = clamp(Q(-1000*J, i), 909, 1760) if i else (1760 if J < 0 else 909)
                Z = (clamp(Q((2000-j)*R-1000*J, 1000-j), 4886, 6740)
                     if j < 1000 else (6740 if J < R else 4886))
                assert (P*P+R*R+(Z-R)**2 > Q(1000*(P-J)**2, 1000+i)
                        + Q(1000*(Z-J)**2, 2000-j))


def grid(low, high):
    return [(i, min(i+10, high)) for i in range(low, high, 10)]


def forward(at, weights, dest, step):
    decay.cache_clear()
    assert len(at) == len(weights)
    return [sum(p*step(x, y) for x, p in zip(at, weights))//S for y in dest]


def backward(at, dest, weights, step):
    decay.cache_clear()
    assert len(dest) == len(weights)
    return [sum(p*step(x, y) for y, p in zip(dest, weights))//S for x in at]


def entrance(t, cell):
    """Strip [0,1.5] entrance derivative, integrated over a height cell."""
    a, b = cell
    assert 0 <= a < b <= 1500 and 0 < t <= 200
    tau = 1000*t
    lead = min(y*free(tau, y) for y in cell)
    # First negative image. The remaining images pair to a positive sum.
    c = 3000-b
    upper = isqrt(S*S*10**6//(6283184*tau))+1
    loss = (c*upper*decay(c*c, 2*tau)[1]+S-1)//S
    return 2*(b-a)*max(0, lead-loss)//t


def unit_prefix(right, separate=False, negative=False):
    """From the minimum to distance one. Work with entrance derivatives."""
    if separate:
        # For shifts >= .04, this keeps B(0)-B(t) above .14.
        assert not right
        at = grid(140, 1500)
        w = forward(at, [entrance(40, x) for x in at], at, mass(160000, 140, 1500))
    else:
        at = grid(0, 1500)
        w = [entrance(200, x) for x in at]

    @lru_cache(None)
    def to_middle(lo):
        mid = grid(lo, 1500)
        keep = [(x, p) for x, p in zip(at, w) if x[0] >= lo]
        return mid, forward(*zip(*keep), mid, mass(500000, lo, 1500))

    @lru_cache(None)
    def to_right_panel(lo, late):
        # A negative shift can move the wall at time .70 to distance .81.
        mid, v = to_middle(lo)
        level = max(late, -160)
        keep = [(x, p) for x, p in zip(mid, v) if x[0] >= level]
        dest = grid(level, 1500)
        return dest, forward(*zip(*keep), dest, mass(110000, level, 1500))

    dest, weights, start = [], [], -400
    for end, low, late in BANDS:
        lo = max(low, -140 if right else -270)
        mid, v = to_right_panel(lo, late) if negative else to_middle(lo)
        keep = [(x, p) for x, p in zip(mid, v) if x[0] >= late]
        part = grid(start, end)
        assert late <= start
        dest.extend(part)
        time = 190000 if negative else 300000
        weights.extend(forward(*zip(*keep), part, mass(time, late, 1500)))
        start = end
    return dest, weights


def shifted_prefixes():
    """Keep triples of cells passing the loss bound for a whole shift panel."""
    left, w = unit_prefix(False)
    same, extra = unit_prefix(False, separate=True)
    right, v = unit_prefix(True)
    assert left == same == right
    far = grid(-350, 1500)
    step = mass(1000000, -DIP, None)

    def tails(x):
        # Sort the far-left cells by their largest squared increment from x.
        pairs = sorted((max(abs(z[0]-x[1]), abs(z[1]-x[0]))**2, step(x, z)) for z in far)
        squares, sums = [], [0]
        for d, p in pairs:
            squares.append(d)
            sums.append(sums[-1]+p)
        return squares, sums

    tables = [tails(x) for x in left]

    def join(y, t, b):
        yy = max(y[0]**2, y[1]**2)
        total = bonus = 0
        for x, p, q, (squares, sums) in zip(left, w, extra, tables):
            room = 240*10**6-1000*max(x[0]**2, x[1]**2)
            # Both ends r of [t,b] must have (1000-r)*yy + r*d < room.
            if t == 0 and room <= 1000*yy:
                continue
            cap = min((room-(1000-r)*yy-1)//r for r in (t, b) if r)
            weight = sums[bisect_right(squares, cap)]
            total += p*weight
            if t >= 40:
                bonus += q*weight
        return total, bonus

    panels = []
    for t in range(0, 200, 10):
        rows = []
        for y, p in zip(right, v):
            total, bonus = join(y, t, t+10)
            rows.append((y, p*total//S**2, p*bonus//S**2))
        panels.append((t, t+10, rows))
    return panels


def fresh_prefix():
    """Keep both half heights within .50, for the disjoint count."""
    # Left: require only the initial wall and no competing dip after .50.
    left, mid = grid(-270, 1500), grid(-640, 2000)
    first = mass(210000, -270, 1500)
    w = forward(left, [first((0, 0), x) for x in left], mid, mass(290000, None, None))
    end = grid(-DIP, 3500)
    keep = backward(mid, end, [S]*len(end), mass(1000000, -DIP, None))
    # Right: join at .50 before continuing to .70 and 1.
    right = grid(-140, 1500)
    first = mass(500000, -140, 1500)
    joint = []
    for x in right:
        allowed = sum(p*q//S for y, p, q in zip(mid, w, keep)
                      if max(x[1]-y[0], y[1]-x[0]) <= 500)
        joint.append(first((0, 0), x)*allowed//S)
    mid, dest = grid(-160, 1500), grid(-400, 550)
    w = forward(right, joint, mid, mass(200000, -160, 1500))
    return dest, forward(mid, w, dest, mass(300000, -400, 1500))


def negative_dip(suffix):
    """Minimum t=-r, .002 <= r <= .110. Return mass in units of S.

    X_+(2) now has time 2-r between the hit and the former observation
    at 2. Its increment from X_+(1) appears in the lattice loss.
    """
    left, p = unit_prefix(False)
    right, q = unit_prefix(True, negative=True)
    far = grid(-350, 1500)
    tail = backward(left, far, [S]*len(far), mass(1000000, -DIP, None))
    order = sorted((max(a*a, b*b), x*y//S) for (a, b), x, y in zip(left, p, tail))
    squares, sums = [], [0]
    for d, w in order:
        squares.append(d)
        sums.append(sums[-1]+w)

    one, early = grid(-400, 1500), grid(-760, 1500)
    late = []
    for a, b, after in suffix:
        for s in range(a, b, 6):
            t = min(s+6, b)
            visit = [min((y+DIP)*free(1000*u, y+DIP)//u for y in cell for u in (s, t))
                     for cell in one]
            restart = [(j-i)*min(free((700-u)*1000, y+DIP) for u in (s, t) for y in (i, j))
                       for i, j in early]
            late.append((t-s, visit, restart, after))

    def dots(rows, vector):
        return [sum(i*j for i, j in zip(row, vector))//S for row in rows]

    total = 0
    for a in range(2, 110, 6):
        b = a+6
        decay.cache_clear()
        # From 1-r to 1, from 1.70 to 2-r, then from 2-r to 2.
        step = mass(b*1000, -400, 1500, shortest=a*1000)
        to_one = [[step(x, y) for y in one] for x in right]
        step = mass((300-a)*1000, -760, 1500, shortest=(300-b)*1000)
        before = [[step(x, y) for x in early] for y in far]
        step = mass(b*1000, -760, 1500, shortest=a*1000)
        onward = [[step(x, y) for y in far] for x in far]

        def allowed(x, y):
            room = 240*10**6-1000*max(z*z for z in x)
            jump = max((x[0]-y[1])**2, (x[1]-y[0])**2)
            cap = min((room-r*jump-1)//(1000-r) for r in (a, b))
            return sums[bisect_right(squares, cap)]

        join = [[allowed(x, y) for y in far] for x in right]
        for width, visit, restart, after in late:
            hit = dots(to_one, visit)
            first = dots(before, restart)
            last = dots(onward, after)
            rem = dots(join, [x*y//S for x, y in zip(first, last)])
            # The factor 1/2 cancels by reflection as for positive shifts.
            total += width*(b-a)*sum(x*y*z for x, y, z in zip(hit, q, rem))//(1000*S*S)
    return total


def dip_masses():
    """Same right-hand continuation for the crossing and the disjoint count."""
    panels = shifted_prefixes()
    at, weights = fresh_prefix()
    reversal = separate = fresh = positive = 0
    suffix = []

    # Backwards from 4.50 to 3.50, then u+1, 2 and 1.70.
    end, outer = grid(-1500, 2600), grid(-1500, 1500)
    tail = backward(outer, end, [S]*len(end), mass(1000000, -1500, 2600))
    at_hit_plus_one, two, early = grid(-350, 420), grid(-350, 1500), grid(-760, 1500)
    for a in range(210, 500, 30):
        b = min(a+30, 500)
        step = mass((1500-a)*1000, -1500, 1500, shortest=(1500-b)*1000)
        w = backward(at_hit_plus_one, outer, tail, step)
        step = mass(b*1000, -350, 1500, shortest=a*1000)
        w = backward(two, at_hit_plus_one, w, step)
        suffix.append((a, b, w))
        w = backward(early, two, w, mass(300000, -760, 1500))
        # First hit of -DIP after time 1 in [1+s/1000, 1+t/1000].
        for s in range(a, b, 2):
            t = s+2

            @lru_cache(None)
            def visit(cell, lo, hi):
                return min((y+DIP)*free(1000*r, y+DIP)//r for y in cell for r in (lo, hi))

            after = sum(p*(y-x)*min(free((700-r)*1000, y+DIP) for r in (s, t))
                        for (x, y), p in zip(early, w))//S
            hit = sum(p*visit(x, s, t) for x, p in zip(at, weights))
            fresh += 2*(t-s)*hit*after//S**2
            for lo, hi, rows in panels:
                hit = bonus = 0
                for x, p, q in rows:
                    k = visit(x, s-hi, t-lo)
                    hit += p*k
                    bonus += q*k
                # Reflection cancels the 1/2 from the minimum decomposition.
                # visit is per thousandth of time, shift density per unit.
                scale = (t-s)*(hi-lo)*after
                if hi <= 90:
                    positive += hit*scale//(1000*S**2)
                reversal += hit*scale//(1000*S**2)
                separate += bonus*scale//(1000*S**2)
    return reversal, separate, fresh, positive, negative_dip(suffix)


def falling_geometry():
    """Rule out a cheap central bin, putting its longer side on the left."""
    A, v = Q('1.9')**3/12, Q(1, 4)
    assert v < A and A*(Q('1.2')**2-1) > v
    assert Q('.86')+Q('.34') == Q('1.2')
    # For x below .86 bound the two increments together. Use a lower
    # bound on the central width as well as the neighbour's overlap.
    for t, slack in [(0, 0), (340, 620), (500, 740)]:
        for i in range(500, 860):
            w = 1-Q(i+1, 1000)
            u = max(0, Q(i+t, 1000)**2-1)
            if A*u > v:
                continue
            e = max(u, (v/A-w*w*(1+u)-w+u)/2)
            upper = (1+u+1/w+(e-u)/w**2)*(v-A*e)
            assert upper < Q(1620-slack, 1000)**2


def falling_mass():
    """Additional first-level mass with two independent minimum bands."""
    h, band, count = 10, 20, 80
    extent = count*band

    def grid(a, b):
        assert (b-a) % h == 0
        return [(i, i+h) for i in range(a, b, h)]

    def matrix(rows, cols, kernel):
        decay.cache_clear()
        return [[kernel(x, y) for y in cols] for x in rows]

    def apply(table, vec):
        assert all(len(row) == len(vec) for row in table)
        return [sum(p*q for p, q in zip(row, vec))//S for row in table]

    def dip(d, cell):
        # Starting at d, keep the minimum in [0, band) until .34.
        # Use the largest Gaussian distance and smallest exponent gap.
        u, v = cell
        if v <= band:
            distance, gap = d-u, d*u
        else:
            assert u >= band
            distance, gap = v+d-2*band, band*(u+d-band)
        return h*free(340000, distance)*(S-decay(2*gap, 340000)[1])//S

    # Forward to .50 in coordinates shifted up by this side's depth d.
    early, mid, late = grid(0, 1800), grid(-620, 1800), grid(-740, 1800)
    step = mass(160000, -620, None)
    forward = matrix(mid, early, lambda x, y: step(y, x))
    prefix = [apply(forward, [dip(d, x) for x in early])
              for d in range(band, extent+1, band)]

    # Back to .60 in coordinates shifted up by the other side's depth.
    dest = grid(-6200, -1620)
    weights = [S]*len(dest)
    for elapsed, cap, src in [
            (1360, -1620, grid(-4000, -1620)),  # 1.50 to 2.86
            (300, None, grid(-3500, -500)),      # 1.20 to 1.50
            (340, -500, grid(-3000, -500)),      #  .86 to 1.20
            (260, None, grid(-740-extent, 1800+extent))]:
        weights = apply(matrix(src, dest, mass(elapsed*1000, None, cap)), weights)
        dest = src

    # At .60 subtract the depth difference to change coordinates.
    backward = matrix(mid, late, mass(100000, -740, None))
    suffix = {}
    for k in range(1-count, count):
        offset = (extent-k*band)//h
        assert dest[offset][0] == late[0][0]-k*band
        suffix[k] = apply(backward, weights[offset:offset+len(late)])

    # At .50 only include pairs of cells entirely within distance .50.
    # Prefix sums integrate the allowed range of the second height.
    radius = 500//h-1
    total = 0
    for i, first in enumerate(prefix):
        for j, second in enumerate(prefix[:i+1]):
            k = i-j
            cum = [0]
            for p, q in zip(second, suffix[-k]):
                cum.append(cum[-1]+p*q//S)
            for r, (p, q) in enumerate(zip(first, suffix[k])):
                centre = r-k*band//h
                lo = max(0, centre-radius)
                hi = min(len(mid), centre+radius+1)
                if lo < hi:
                    total += (1 if k == 0 else 2)*(p*q//S)*(cum[hi]-cum[lo])
    return total*10**9//S**2


@lru_cache(None)
def bridge_cdf(tau, u, v):
    """Outward bounds on S times two-sided survival of a zero bridge."""
    assert tau > 0 and min(u, v) >= 0
    if not u or not v:
        return 0, 0
    w = u+v
    # From |k|=m+1 the images are bounded by exp(-2 (|k|-1)^2 w^2/tau).
    # Bound the series on each side by its first term plus an integral.
    m = min(128, 1+isqrt(24*tau//(w*w)))

    def term(x):
        a = 2*x*x
        return decay(a, tau) if a < 200*tau else (0, 1)

    low = high = 0
    for k in range(-m, m+1):
        a, b = term(k*w)
        c, d = term(k*w+u)
        low += a-d
        high += b-c
    q = 4*m*w*w
    tail = (4*term(m*w)[1]*(q+tau)+q-1)//q
    return max(0, low-tail), min(S, high+tail)


def bridge_rejection(variances, tube, vectors):
    """Lower mass in the tube outside all terminal boxes. Integer radii
    come in pairs (-,+), with variances in squared radius units."""
    vectors = frozenset(tuple(w) for w in vectors)
    assert len(tube) == 2*len(variances)
    assert all(isinstance(b, int) and b > 0 for b in (*tube, *variances))
    for w in vectors:
        assert len(w) == len(tube)
        assert all(isinstance(a, int) and 0 <= a <= b for a, b in zip(w, tube))

    @lru_cache(None)
    def visit(i, active):
        if i == len(variances):
            return 0 if active else S
        tau = variances[i]
        x = sorted({0, tube[2*i], *(w[0] for w in active)})
        y = sorted({0, tube[2*i+1], *(w[1] for w in active)})
        total = 0
        for a, b in zip(x, x[1:]):
            for c, d in zip(y, y[1:]):
                mass = (bridge_cdf(tau, b, d)[0] + bridge_cdf(tau, a, c)[0]
                        - bridge_cdf(tau, a, d)[1] - bridge_cdf(tau, b, c)[1])
                if mass > 0:
                    rest = frozenset(w[2:] for w in active if w[0] >= b and w[1] >= d)
                    total += mass*visit(i+1, rest)
        assert 0 <= total <= S*S
        return total//S

    return visit(0, vectors)


def check_bridge_union():
    # Cross-check with inclusion-exclusion on three overlapping boxes.
    from itertools import combinations
    tube = (4, 4, 4, 4)
    boxes = [(1, 3, 3, 2), (2, 2, 2, 3), (3, 1, 4, 4)]
    tau = (4, 4)
    value = bridge_rejection(tau, tube, boxes)
    low = high = 0
    for n in range(4):
        for subset in combinations(boxes, n):
            a, b, c, d = map(min, zip(tube, *subset))
            l, h = bridge_cdf(4, a, b)
            p, q = bridge_cdf(4, c, d)
            low += -h*q if n % 2 else l*p
            high += -l*p if n % 2 else h*q
    assert 0 < low < high <= S*S
    assert value*S <= high and high-value*S < S*S//10000
    assert value == bridge_rejection(tau, tube, iter(boxes + [boxes[0]]))
    assert bridge_rejection(tau, tube, [tube]) == 0
    assert bridge_rejection(tau, tube, []) > value
    print('Bridge union check in millionths:', value*10**6//S)


if __name__ == '__main__':
    import sys
    check_bridge_union()
    if sys.argv[1:] == ['--bridges']:
        sys.exit(0)
    geometry()
    second_triple()
    side = derivative()
    assert side**2 * 10**47 > 340*1000*S*S
    print('First-level shared-bin crossings, lower bound in units of 1e-47:',
          side**2 * 10**47 // (1000*S*S))
    unit_lattice()
    dip_geometry()
    change, separate, fresh, positive, negative = dip_masses()
    assert positive*10**12 >= 19490*S and negative*10**12 >= 19726*S
    assert (positive+negative)*10**12 > 39200*S
    assert change*10**12 >= 27270*S and positive <= change
    assert fresh*10**9 > 500*S and separate*10**9 > 8*S and separate <= change
    print('Positive and negative shifts in trillionths:',
          positive*10**12//S, negative*10**12//S)
    print('Second-triple reversals, lower bound in trillionths:', (positive+negative)*10**12//S)
    print('Second-triple additions, first-level billionths:', fresh*10**9//S)
    print('Disjoint shifted reversals, first-level billionths:', separate*10**9//S)
    falling_geometry()
    extra = falling_mass()
    assert extra >= 3194
    print('Falling paths, additional first-level billionths:', extra)
