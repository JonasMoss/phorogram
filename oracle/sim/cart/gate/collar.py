"""Enclose the middle-half maximum distribution under a linear parent wall."""
from functools import cache
from math import isqrt
from strip import up

D = 64                       # wall and maximum grid per height unit
Q = 10**9                    # probability and density units
STEP = 2*D                   # half panels for Simpson
WALLS = (-96,-64,-48,-32,-16,0,16,32,48,64,96,128)
LEFT = -6*STEP
ERROR = 256                  # Simpson and lower tail in Q units


@cache
def exponential(k,scale=1):
    """Bracket exp(-k/(12*scale*STEP^2)) by binomial bounds."""
    s = 10**27
    den = 12*STEP**2*2**36*scale
    assert 0 <= k <= den
    lo = s-up(k*s,den)
    hi = up(s*den,den+k)
    for _ in range(36):
        lo,hi = lo*lo//s,up(hi*hi,s)
    return lo*Q//s,up(hi*Q,s)


def factor(a,b):
    """Bracket sqrt(a/(b*pi))."""
    k = isqrt(a*10**12*Q**2//(b*3141592653590))
    assert a*10**12*Q**2 <= (k+1)**2*b*3141592653589
    return k,k+1


CDF_FACTOR = factor(1,12)
DENSITY_FACTOR = factor(2,3)


def normal_grid():
    """Enclose Phi(k/(STEP*sqrt(6))) at nonnegative k."""
    out = [(Q//2,Q//2)]
    lo = hi = 0
    for i in range(1,18*STEP+1):
        for k,w in [(2*i-2,1),(2*i-1,4),(2*i,1)]:
            a,b = exponential(k*k,4)
            lo += w*a
            hi += w*b
        den = 6*STEP*Q
        out.append((Q//2 + CDF_FACTOR[0]*lo//den-1,
                    Q//2 + up(CDF_FACTOR[1]*hi,den)+1))
    return out


NORMAL = normal_grid()


def cdf(k):
    if k<0:
        lo,hi = NORMAL[-k]
        return Q-hi,Q-lo
    return NORMAL[k]


def density(y,w):
    """Density of the first search ordinate and survival under w.
    y and w are half-grid indices. None means no maximum cap."""
    a,b = exponential(8*y*y)
    if w is None:
        u,v = a*Q,b*Q
    else:
        f,g = cdf(3*w-y)
        c,d = exponential(8*(y*y-y*w+w*w))
        p,q = cdf(w+y)
        u,v = max(0,a*f-d*q),max(0,b*g-c*p)
    return DENSITY_FACTOR[0]*u//Q**2,up(DENSITY_FACTOR[1]*v,Q**2)


@cache
def column(cap):
    """Lower/upper weighted masses, for all collar slopes simultaneously."""
    if cap>4*D+1:
        return column(4*D+1)
    if cap < -3*D:
        return [(0,Q*4)]*len(WALLS)
    w = None if cap>4*D else cap*2
    out = []
    lo = hi = a = b = 0
    pos = LEFT
    for h in WALLS:
        end = 2*h if w is None else min(w,2*h)
        while pos<end:
            for y,k in [(pos,1),(pos+1,4),(pos+2,1)]:
                p,q = density(y,w)
                lo += k*p
                hi += k*q
                a += k*y*p
                b += k*y*q
            pos += 2
        den = 3*STEP**2
        lower = max(0,(2*h*lo-a)//den-ERROR)
        upper = up(2*h*hi-b,den)+ERROR
        assert 0 <= lower <= upper
        out.append((lower if w is not None else 0,upper))
    return out
