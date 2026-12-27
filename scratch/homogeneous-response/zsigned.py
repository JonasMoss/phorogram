"""Signed bridge comparison in oracle/notes/homogeneous-gap.md.

All certificate decisions use integer or rational arithmetic. No simulation,
fixed-point convergence or numerical optimisation is assumed.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

bounds = run_path(str(Path(__file__).with_name('check-bin-response.py')))
I = bounds['I']
gauss_tail = bounds['gauss_tail']
normal_grid = bounds['normal_grid']
S = I.S
rate = 8
order = 4
drifts = [Q(k, 4) for k in [-16, -12, -10, *range(-8, 5), 8, 16]]


# (-d/ds)^n exp(-a*k), k = sqrt(2s), has polynomial factor
# sum_m d[n,m] a^(2n-m) k^(-m).
@lru_cache(None)
def factors(n):
    if n == 0:
        return {0: 1}
    row = {}
    for m, v in factors(n-1).items():
        row[m+1] = row.get(m+1, 0) + v
        if m:
            row[m+2] = row.get(m+2, 0) + m*v
    return row


@lru_cache(None)
def integral(x, j, p):
    # Integral from x to infinity of c^p I_j(c).
    ans = x**p * kernel(x, j+1)
    if p:
        ans += p * integral(x, j+1, p-1)
    return ans


@lru_cache(None)
def kernel(x, j):
    e, h = gauss_tail(x)
    if j <= 2:
        return (x*e, e, h)[j]
    return (kernel(x, j-2) - x*kernel(x, j-1))/(j-2)


@lru_cache(None)
def polynomial(b, i, j):
    # Coefficients of c^p I_m(c) after expanding the two factors.
    table = {}
    for l, u in factors(i).items():
        a = 2*i-l
        for k, v in factors(j).items():
            r = 2*j-k
            for h in range(a+1):
                for g in range(r+1):
                    d = u*v*comb(a,h)*comb(r,g)*b**(a-h)*(-b)**(r-g)/2**(a+r)
                    ix = (l+k, h+g)
                    table[ix] = table.get(ix, Q(0))+d
    return [(m,p,v) for (m,p),v in table.items() if v]


def tails(b, x):
    def moment(i, j, h):
        return sum(v*integral(x, m, p+h) for m,p,v in polynomial(b, i, j))

    for i in range(order+1):
        j = order-i
        yield [comb(order,i)*moment(i+f, j, h)
               for f,h in [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0)]]


def bridge_cells(b):
    # Thin each cell independently to its lower probability. On the
    # discarded mass use a deterministic endpoint of the bridge.
    left = list(tails(b, abs(b)))
    norm = gauss_tail(abs(b))[0]
    for j in range(23):
        x = abs(b)+Q(j, 6)
        right = list(tails(b, x+Q(1, 6)))
        for v, w in zip(left, right):
            prob,c,cc,p,cp,pp = [(a-d)/norm for a,d in zip(v,w)]
            if prob.lo*10**9 < S or p.lo <= 0 or pp.lo <= 0:
                continue
            c,cc,p,cp,pp = [a/prob for a in (c,cc,p,cp,pp)]
            sigma = (p*p*p/pp).sqrt()
            yield (x+b, prob.lo, (c+b)/2, p, (cc-c*c)/4, pp-p*p,
                   (cp-c*p)/2, sigma.lo)
        left = right


def continuation(q, sigma, w, slopes, ga):
    # Support the piecewise linear cost at the contracted conditional
    # means. Return the lower value and an interval for the mean slope.
    a = b = 0
    for g, p in ga:
        loc = q.lo + sigma*g//S + 5*S
        i = min(max(loc*rate//S, 0), len(slopes)-1)
        a += p*(w[i]*S + (loc-i*(S//rate))*slopes[i])
        b += p*slopes[i]
    value = a//S**2-20*(1+q.hi-q.lo)
    return I(value, value), I(b//S, -(-b//S))


def lower(a, b, c):
    # A quadratic lower bound on the whole line. Charge the uncertainty
    # of the linear term using |y| <= 1+y^2.
    err = b.hi-b.lo
    return a.lo-err, b.lo, c.lo-err


def action(z, s, b, cells, t, alpha, w, slopes, ga, c):
    v = z-s*b
    for low, prob, m, p, vm, vu, mu, sigma in cells:
        x = s*m+v*p
        vx = vm+v*v*vu+2*s*v*mu
        xu = s*mu+v*vu
        h = 1+p
        inv = I(1)/h
        cost, beta = continuation(z-x, sigma, w, slopes, ga)
        a = inv+vu*inv*inv/2
        d = 2*a*x-xu*inv+t*h
        f = a*x*x-xu*x*inv+(c+Q(1,2))*vx+c*((z-x)*(z-x)+p)
        f += cost+t*(2*p*z-h*x-xu)-t*t*(h*h*h+(4+2*p)*vu)/12-alpha*h
        # Require s*y >= cutoff/rate. These two tests check the sign
        # of the derivative at the least M for U=0 and U=1.
        first = (s*(2*c*z+t+beta-x*inv)-(c+Q(1,2))*low)/(1+inv)
        second = s*(2*t+beta-z)+(1+2*c)*b-(c+Q(1,2))*low
        cutoff = -(-rate*max(first.hi,second.hi)//S)
        yield cutoff, prob, lower(a-c, d, f)


def evaluate(poly, k):
    a,b,c = poly
    return (a*k+2*rate*b)*k+4*rate*rate*c


def choose(rows, k, limit, base):
    # Each direction may use a different tilt, fixed over the segment.
    chosen = [(base[0], S, base[1])]
    best = 0
    if limit is None:
        return chosen
    for row in rows:
        values = []
        gain = mass = 0
        for cutoff, prob, poly in row:
            if limit >= cutoff:
                score = evaluate(poly, k)
                if score > base[0]:
                    values.append((score, prob, poly))
                    gain += prob*(score-base[0])
                    mass += prob
        if gain > best:
            assert mass <= S
            best = gain
            chosen = values+[(base[0], S-mass, base[1])]
    return sorted(chosen)


def combine(a, b):
    # For each pair of independent draws use the polynomial that was
    # higher at the segment midpoint. Break ties in favour of a.
    coeff = [0, 0, 0]
    for first, second, tie in [(a, b, 1), (b, a, 0)]:
        j = mass = 0
        for value, p, poly in first:
            while j < len(second) and second[j][0] < value+tie:
                mass += second[j][1]
                j += 1
            for i, v in enumerate(poly):
                coeff[i] += mass*p*v
    return coeff


def certify(cells, width, alpha, price, data, grid, c=Q(1,2)):
    ga = za = normal_grid(grid)
    t = I(width**3).sqrt()
    w = [v*(S//10**6) for v in data]
    slopes = [rate*(v-u) for u,v in zip(w,w[1:])]
    assert slopes == sorted(slopes)
    assert -20*S <= slopes[0] <= slopes[-1] <= 20*S
    center = 5*rate
    assert len(slopes) == 2*center
    sums = [[0,0,0] for _ in slopes]
    tail = continuation(I(0), S, w, slopes, ga)[0]
    for zz, pz in za:
        z = I(zz, zz)
        q = continuation(z, 0, w, slopes, ga)[0]
        left = lower(I(1-c), t, c*z*z+q-t*t/12-alpha)
        right = lower(I(Q(1,2)-c), z+2*t, z*z/2+tail+c-t*t*2/3-2*alpha)
        pos, neg = [[list(action(z, s, b, cells[b], t, alpha, w, slopes, ga, c))
                     for b in drifts] for s in [1,-1]]
        for j in range(-center,center):
            k = 2*j+1
            base = max((evaluate(f, k), f) for f in (left,right))
            a = choose(pos, k, j if j > -center else None, base)
            b = choose(neg, k, -j-1 if j < center-1 else None, base)
            for i,v in enumerate(combine(a,b)):
                sums[j+center][i] += pz*v
    margins = []
    for i, coeff in enumerate(sums):
        a,b,c = [Q(x, S**4) for x in coeff]
        l,r = Q(i-center, rate), Q(i+1-center, rate)
        b -= Q(slopes[i], S)
        c += (slopes[i]*l-w[i])/S-price
        if a <= 0:
            assert 0 < i < 2*center-1
            margins.append(min(a*pt*pt+b*pt+c for pt in (l,r)))
            continue
        point = -b/(2*a)
        if i:
            point = max(point,l)
        if i < 2*center-1:
            point = min(point,r)
        margins.append(a*point*point+b*point+c)
    print('Floor, price, score, minimum margin (millionths):',
          width, price, alpha, min(margins)*10**6//1, flush=True)
    return margins


# Candidate potentials in millionths at multiples of 1/8 from -5 to 5.
# The two outer segments continue linearly to infinity. The exact
# inequalities above apply to any supplied table passing the checks.
tests = [
    ('1.02', '.30', '2.046', '.95', '1.058', '.83', 4, [
        8058528, 7570302, 7098423, 6641153, 6200055, 5773718, 5363481,
        4967607, 4588024, 4222946, 3873396, 3538992, 3219812, 2915301,
        2625958, 2351843, 2091487, 1847286, 1616319, 1400955, 1199356,
        1012241, 839677, 679973, 535690, 403872, 286125, 182288,
        90401, 13099, -51906, -104548, -143556, -170592, -185140,
        -186269, -175363, -151811, -114012, -63718, 0, 79581,
        173949, 284036, 411516, 557302, 721943, 906593, 1112418,
        1340242, 1590930, 1864433, 2161537, 2481786, 2825112, 3191272,
        3579326, 3988527, 4417766, 4866040, 5332116, 5815754, 6316007,
        6832145, 7363560, 7909443, 8469170, 9043021, 9631054, 10233255,
        10849540, 11479581, 12123296, 12781218, 13453513, 14140509, 14841517,
        15556644, 16286703, 17031815, 17791203,
    ]),
    ('1.05', '.14', '2.19', '1.02', '1.027', '.83', 4, [
        7834294, 7352057, 6885414, 6434115, 5998290, 5577840, 5172824,
        4782901, 4408400, 4049374, 3704963, 3376363, 3062315, 2763625,
        2479398, 2211050, 1956078, 1717116, 1492317, 1281712, 1086112,
        904061, 737139, 583140, 443798, 318373, 205514, 107119,
        21619, -50906, -109825, -156715, -190466, -211005, -219980,
        -215769, -198393, -169164, -126482, -69617, 0, 83811,
        183742, 298798, 430417, 580322, 749075, 937386, 1146163,
        1376855, 1629915, 1905430, 2204634, 2527387, 2873113, 3241584,
        3632405, 4044511, 4477261, 4929791, 5401026, 5889997, 6395970,
        6918022, 7455237, 8007074, 8573458, 9154378, 9749553, 10358890,
        10981995, 11618845, 12269558, 12934695, 13614235, 14307966, 15015530,
        15737760, 16474872, 17226467, 17992317,
    ]),
    ('1.08', '.01', '2.3136', '1.05', '1.002', '.83', 4, [
        7602281, 7126093, 6664853, 6219637, 5789282, 5374815, 4975187,
        4591355, 4222198, 3869141, 3530292, 3207433, 2898929, 2606107,
        2327689, 2064761, 1816064, 1582037, 1363366, 1158070, 968209,
        792041, 630473, 482852, 348655, 229059, 122358, 29207,
        -50010, -116894, -170073, -210465, -238728, -253328, -255711,
        -245788, -222667, -186697, -138449, -76169, 0, 89461,
        193622, 314272, 450898, 604393, 777222, 968932, 1181202,
        1414745, 1670331, 1948601, 2249762, 2574340, 2922105, 3292966,
        3686374, 4101710, 4538039, 4994495, 5470117, 5963964, 6474915,
        7002142, 7545104, 8103304, 8676513, 9264334, 9866503, 10482511,
        11112370, 11756065, 12414067, 13086351, 13772894, 14473230, 15187725,
        15916872, 16660863, 17419087, 18191709,
    ]),
    ('1.09', '0', '2.331', '1.08', '1', '.8257', 6, [
        7516790, 7042676, 6583453, 6140292, 5711949, 5299564, 4901947,
        4520214, 4153105, 3802109, 3465325, 3144541, 2838134, 2547385,
        2271105, 2010218, 1763668, 1531725, 1315180, 1111997, 924273,
        750319, 590863, 445435, 313378, 196002, 91570, 540,
        -76429, -141033, -191976, -230064, -256075, -268483, -268506,
        -256413, -231117, -192854, -142523, -78263, 0, 91454,
        197261, 319686, 457725, 612447, 786374, 979206, 1192182,
        1426323, 1682352, 1961136, 2262727, 2587801, 2935900, 3307252,
        3701243, 4117329, 4554625, 5012170, 5489085, 5984304, 6496812,
        7025711, 7570577, 8130828, 8706107, 9296125, 9900415, 10518549,
        11150556, 11796502, 12456724, 13131260, 13819944, 14522422, 15239137,
        15970512, 16716612, 17476977, 18251762,
    ]),
]
cells = {b: list(bridge_cells(b)) for b in drifts}
for d, p, alpha, start, u, risk, grid, data in tests:
    d, p, alpha, start, u, risk = map(Q, (d, p, alpha, start, u, risk))
    assert 1 <= u and d >= start and p >= 0 and risk**3 > Q(27,48)
    saving = bounds['spacing'](start/u**2)
    assert alpha+p/2 > d*(risk+Q('1.329')-saving)
    assert (risk+Q('1.329')*u-alpha/d-saving)**3 < Q(9,16)*(2-2/u**3)*p*p
    assert min(certify(cells,d,alpha,p,data,grid)) > 0
