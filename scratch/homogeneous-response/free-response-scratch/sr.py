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

from bridge import *
bounds=globals()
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


def action(z, s, b, cells, t, alpha, w, slopes, ga):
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
        f = a*x*x-xu*x*inv+vx+((z-x)*(z-x)+p)/2
        f += cost+t*(2*p*z-h*x-xu)-t*t*(h*h*h+(4+2*p)*vu)/12-alpha*h
        # Require s*y >= cutoff/rate. These two tests check the sign
        # of the derivative at the least M for U=0 and U=1.
        first = (s*(z+t+beta-x*inv)-low)/(1+inv)
        second = s*(2*t+beta-z)+2*b-low
        cutoff = -(-rate*max(first.hi,second.hi)//S)
        yield cutoff, prob, lower(a-Q(1,2), d, f)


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


def certify(cells, width, alpha, price, data, grid):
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
        left = lower(I('.5'), t, z*z/2+q-t*t/12-alpha)
        right = lower(I(0), z+2*t, z*z/2+tail+Q(1,2)-t*t*2/3-2*alpha)
        pos, neg = [[list(action(z, s, b, cells[b], t, alpha, w, slopes, ga))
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
        assert a > 0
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
# The last two segments continue linearly to infinity. Only the exact
# inequalities verified above matter, not how these test values were chosen.
for b in drifts:
 vals=list(tails(b,abs(b)))
 expected=bridge_tails(b,abs(b))
 allv=[sum(v) for v in zip(*vals)]
 assert all(x.lo<=y.hi and y.lo<=x.hi for x,y in zip(expected,allv))
 assert 0 < sum(row[1] for row in bridge_cells(b)) <= S
print("Moments for all signed bridge drifts agree with exact baseline")
