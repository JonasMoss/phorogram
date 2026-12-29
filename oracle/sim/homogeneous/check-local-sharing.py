"""Bounds for 'Sharing two bins between neighbouring triples'
and 'Two increments at a common cut'.

Check the geometry at both signs of the mark, then integrate one Brownian
side using killed transition densities. All decisions use integers or rationals.
"""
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
        # First sine term, with a relative allowance for all the others.
        lead = decay(3141593**2*tau, 2*10**12*width**2)[0]
        err = 5*decay(3*3141592**2*shortest, 2*10**12*width**2)[1]
        assert err < S
        factor = 2*lead*(S-err)//S

        def sine(cell):
            u = min(cell[0]-lo, hi-cell[1])
            return 3*u*width**2-4*u**3

        def spectral(x, y):
            return (y[1]-y[0])*factor*sine(x)*sine(y)//width**7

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
    noise = lo*reach/2-1-2*eps
    assert noise > 0 and 2*(Q('.571')*(reach**2-1)+noise**2) > Q('8.14')
    assert 6*(1+6*hi)**2 < 1800
    assert 1800+12*(Q(22, 7)**2)/(8*eps**2) < 4*10**14


def dip_geometry():
    """(D1) A dip inaccessible to old endpoints on the longer side."""
    v, A = Q('.26'), Q('1.9')**3/12
    lo, hi = Q('2.618'), Q('2.619')
    M, D, end = Q('.76'), Q('1.94'), Q('1.37')
    assert lo**2 < 12*A < hi**2
    assert A*(Q('1.21')**2-1) > v and 2*A > v
    assert end+Q('1.21')/2 == Q('1.975') and Q('1.21')+2 < 4
    assert end+3 == Q('4.37') and D < lo and M < lo
    assert 2*Q('.33')**2 < Q('.24')

    # Unit lattice [-1,2]. P=Y(-1), R=Y(1), Z=Y(2), J=Y(y).
    p, r = Q('.97'), Q('1.07')
    z, top = Q('5.23'), Q('6')
    assert p < lo/2-Q('.33') and hi/2-Q('.24') < r
    assert z < 2*lo and 2*hi+M < top and 2*r < z
    for i in range(1000):
        a, b = Q(i, 1000), Q(i+1, 1000)
        for J in (lo*a*a/2-Q('.35'), hi*b*b/2+M):
            gap = (p*p+r*r+(z-r)**2
                   -max((p-J)**2, (r-J)**2)/(1+a)-(z-J)**2/(2-b))
            slope = 2*(z-r-(z-J)/(2-b))
            assert gap+min(0, slope)*(top-z) > 0

    # Compare the second triple to a split at u, adding u+1 in the
    # last case. L bounds the linear coefficient, W the noise squares.
    for k, s in [(2, 0), (3, 0), (3, 1)]:
        for P in (Q('1.21'), Q('1.975')):
            for C in (1, 2):
                n = P+C+s
                W = (D-M)**2-v-4*M*M
                if k == 2:
                    L = n*D-(n+2*(end-Q('.5')))*M
                elif not s:
                    L = n*D-(n+2*(n-2))*M
                    W += 2*M*(D-M)
                else:
                    L = (P+1)*D-(n+2*P-1)*M+Q('.2')*(1+C)
                    W += (D-Q('.2'))**2-(D-M)**2/2
                assert L > 0
                assert lo*L+W-A*(P**3+C**3+s-n**3/k**2) > Q('.04')


def dip_mass():
    """Require a visit to -1.94 in [1.21, 1.37] on one Brownian half."""
    def hit(x, y):
        distance = x[1]+1940+max(abs(y[0]+1940), abs(y[1]+1940))
        return (y[1]-y[0])*free(160000, distance)

    grid, weights = [(0, 0)], [S]
    # End heights and transitions. For the observation one unit after
    # the first hit, use lower bounds uniform in the unknown hit time.
    for a, b, step in [
            (-330, -240, mass(1000000, -350, 760)),    # 1
            (-760, 760, mass(210000, -760, 760)),      # 1.21
            (-2540, 0, hit),                            # 1.37
            (-760, 760, mass(130000, None, None)),     # 1.50
            (0, 760, mass(500000, -760, 760)),         # 2
            (-760, -200, mass(370000, -760, 760, shortest=210000)),    # u+1
            (-760, 760, mass(2160000, -760, 760, shortest=2000000))]:  # 4.37
        dest = [(i, i+5) for i in range(a, b, 5)]
        weights = [sum(p*step(x, y) for x, p in zip(grid, weights))//S for y in dest]
        grid = dest
        decay.cache_clear()
    return sum(weights)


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


if __name__ == '__main__':
    geometry()
    second_triple()
    side = derivative()
    assert side**2 * 10**47 > 8*1000*S*S
    print('First-level shared-bin crossings, lower bound in units of 1e-47:',
          side**2 * 10**47 // (1000*S*S))
    dip_geometry()
    dips = dip_mass()**2
    assert dips*10**31 > 13*S*S
    print('First-level second-triple crossings, lower bound in units of 1e-31:',
          dips*10**31//(S*S))
    falling_geometry()
    extra = falling_mass()
    assert extra >= 3194
    print('Falling paths, additional first-level billionths:', extra)
