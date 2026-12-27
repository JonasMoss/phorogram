"""Lower costs on full-history signed subtrees with two endpoint constraints.

Use lengths in cells of width 1/N. Each endpoint has either a line over
its first quarter or no additional information. See cart-propagation.md.
"""
from bisect import bisect_left
from functools import cache
from math import isqrt

from collar_pair import D, FREE, HEIGHTS, LIMIT, Q, denominator, strip

N = 64
UNIT = 48*N**3                 # costs per unit
M = 2*D                      # signals per unit
CUTOFF = 67*N//100
MAX = 27*N//8                 # longest direct child of a length 4.5 example


def up(a,b):
    return -(-a//b)


def signal(i):
    """Upper signal A in units of 1/M."""
    return 1+isqrt(((i+1)**3*M*M-1)//(16*N**3))


@cache
def steps(a):
    """Threshold w for max Y, upper m given that threshold, required -min Y."""
    rows = []
    for w in range(-up(a,2),2*D+1):
        cap = a+2*w
        if w>0:
            cap = max(cap,up(867*a,1000)+up(2000*w,866))
        s = up(a+max(up(289*a,1000),cap),2)
        assert s <= LIMIT
        rows.append((w,cap,s))
    return rows


@cache
def rates(a,i,j):
    """Unnormalized lower masses on each maximum band, plus upper cap mass."""
    assert i<=j
    prev = -LIMIT
    out = []
    small = up(1289*a,2000)
    for w,cap,s in steps(a):
        def delta(x):
            return (strip(-x,w,i,j)[0]-strip(-x,prev,i,j)[1],
                    strip(-x,w,i,j)[1]-strip(-x,prev,i,j)[0])
        cross = max(0,delta(LIMIT)[0]-delta(s)[1])
        low = 0 if w>=0 or small>=s else max(0,delta(s)[0]-delta(small)[1])
        den = strip(-LIMIT,w,i,j)[1]+Q//10**10
        out.append((cross,low,den))
        prev = w
    return out


@cache
def cut_state(i,k,cap):
    """A child in cell k of a parent in cell i, with 0 < m <= cap/M."""
    if 3*k < i+1:
        return FREE
    # H <= m/(4 sqrt(1-p)) - 3 A_child/4. Round the two terms apart.
    den = max(i-k-1,1)
    scale = 1 << 16
    first = 1+isqrt((cap**2*scale**2*D**2*i-1)//(16*M**2*den))
    second = isqrt(9*k**3*D**2*scale**2//(256*N**3))
    return bisect_left(HEIGHTS,up(first-second,scale))


@cache
def child_pair(i,d):
    """Universal child floor and full-gain amounts for each maximum band."""
    b = 4*i**3
    g = 9*i**3//4
    pairs = [(j,i-j,max(g,12*i*j*(i-j))) for j in range(i//4,i//2+1)]

    def kids(cap):
        def cost(k):
            h = FREE if cap is None else cut_state(i,k,cap)
            return value(k,d-1,h,FREE)
        table = {k:cost(k) for k in range(i//4-1,i-i//4+1)}
        return min(table[j]+min(table[k],table[k-1])+(gain if cap else 0)
                   for j,k,gain in pairs)

    base = kids(None)
    full = [b if cap<=0 else min(b,kids(cap)) for _,cap,_ in steps(signal(i))]
    assert base<=g and base<=full[-1] and full==sorted(full,reverse=True)
    return base,full


def combined(i,d,h,k):
    a = signal(i)
    g = 9*i**3//4
    base,full = child_pair(i,d)
    return integrate(a,base,full,g,UNIT,h,k)


def integrate(a,base,full,g,unit,h,k):
    """Combine the two extrema tests in the supplied cost units."""
    assert len(full)==len(steps(a)) and full[-1]>=base
    total = best = 0
    for (w,_,_),target,(cross,low,den) in zip(steps(a),full,rates(a,h,k)):
        # On a negative maximum with sufficient opposite peak, agreement
        # alone pays the squared distance from zero up to the gain.
        partial = min(target-base,g,w*w*unit//(D*D))
        total += (target-base)*cross+partial*low
        # Either the process stays under w or the winning positive noise
        # is large enough to cover this much even without a negative peak.
        escape = max(0,2000*w-134*a)**2*unit//(1000*M)**2
        if escape:
            best = max(best,min(escape,g,total//den))
    return base+max(best,total//denominator(h,k))


@cache
def value(i,d,h=FREE,k=FREE):
    """Full-history cost, monotone by allowing either line to be loosened."""
    assert 0 <= i <= MAX and d >= 0 and 0 <= h <= k <= FREE
    if i < CUTOFF:
        return 4*i**3
    if d==0:
        return 0
    cost = combined(i,d,h,k)
    if h<k:
        cost = max(cost,value(i,d,h+1,k))
    if k<FREE:
        cost = max(cost,value(i,d,h,k+1))
    assert 0<=cost<=4*i**3
    return cost
