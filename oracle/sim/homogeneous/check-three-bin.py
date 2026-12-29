"""Risk of a free fit on a deterministic span of three minimum widths."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

N = 64                      # cells per unit of z, v
S = 10**9                   # units for lengths, square roots and lower masses
assert S % N == 0
H = S//N
K = 3*N


@lru_cache(None)
def moments(i, a):
    """Bounds for exp(-a*v^2) and its integral from zero to v=i/N."""
    v = Q(i, N)
    power = value = area = Q(1)
    for j in range(1, 141):
        power *= -a*v*v/j
        value += power
        area += power/(2*j+1)
    return value-power, value, v*(area-power/281), v*area


def weights():
    # Omit the joint constant 2*sqrt(3)/pi until the last step.
    gz, gv = [], []
    for i in range(K+1):
        _, _, l, h = moments(i, 1)
        el, eh, _, _ = moments(i, 2)
        _, _, u, w = moments(i, 3)
        assert el >= 0 and l >= 0
        gz.append((l,h))
        gv.append((u-eh*h,w-el*l))

    def lower(cdf):
        return [max(0, (b[0]-a[1])*S//1) for a,b in zip(cdf,cdf[1:])]

    z = lower(gz)
    return z[::-1]+z, lower(gv)


Z, V = weights()
factor = Q('1.10265')
assert (Q(355,113)*factor)**2 < 12
unit = isqrt(3*S*S//2)
m = isqrt(27*S*S//16)+1


def span(a,b):
    # For d in [a,b]/200 enclose t=d^(3/2).
    lo = isqrt(S*S*a**3//200**3)
    hi = isqrt(S*S*b**3//200**3)+1

    # At fixed t, lower L at z+v=i/N, in units 1/S.
    def peaks(t):
        return [unit*max(0,min(t+i*H,(18*t+16*i*H)//17))//S
                for i in range(-K,2*K+1)]

    left, right = peaks(lo), peaks(hi)
    s = 5*lo*lo//16
    cap = 2*lo*lo
    two = [s+max(0,min(x-m*lo//S-1,y-m*hi//S-1))**2
           for x,y in zip(left,right)]
    p = [x*x-2*lo*lo for x in left]
    q = [x*x-2*hi*hi for x in right]
    # For a possible single bin charge at most 2t^2 if L^2 <= 3.
    limited = [min(c,cap) if x*x <= 3*S*S else c for c,x in zip(two,left)]
    total = adaptive = 0
    for i,w in enumerate(Z):
        z = (i-K)*H
        shift = 4*lo*z
        shift2 = 4*hi*z
        floor = 2*min(z*z,(z+H)**2)
        line = clipped = 0
        for j,prob in enumerate(V,i):
            # Corner lower bounds with interpolation error in z.
            old = max(floor,min(p[j]-shift, q[j]-shift2,
                                p[j+1]-shift-4*lo*H,q[j+1]-shift2-4*hi*H)
                      -3*H*H//8-1)
            val = min(limited[j],old)
            line += val*prob
            clipped += min(val,cap)*prob
        total += w*line
        adaptive += w*clipped
    base = 1+Q(lo**2,4*S*S)
    return [(base+factor*k/S**4)*200/(3*b) for k in (total,adaptive)]


if __name__ == '__main__':
    rows = [(i,*span(i,i+1)) for i in range(70,640)]
    tests = [
        ("Limited price or no single bin", min(b for i,b,c in rows), ".90"),
        ("Any price, d >= 1.3", min(c for i,b,c in rows if i>=260), ".85"),
        ("Any price, d = 1.9", span(380,380)[1], ".95"),
    ]
    for title, value, target in tests:
        print(title, "lower bound (millionths)", value*10**6//1)
        assert value > Q(target)
