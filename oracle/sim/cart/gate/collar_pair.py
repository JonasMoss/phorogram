"""Weighted bridge strip masses for two inherited endpoint bounds.

Times 1 to 3 in a bridge of duration 4. At each end of the search the
weight is (H-y)_+ or 1. See notes/cart-propagation.md for error bounds.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from certify_contact import PI, T, rule

D = 8                         # strip grid per unit
LIMIT = 8*D
HEIGHTS = tuple(range(-12,17,2))+(24,)
FREE = len(HEIGHTS)
Q = 10**18
ERROR = 10**10                # absolute 1e-8 per unnormalized strip


def exp_neg(x):
    """Enclose exp(-x) to within two units by binomial bounds."""
    scale = 10**60
    n = 1 << 90
    a,b = x.as_integer_ratio()
    assert 0 <= a <= n*b
    lo = scale*(n*b-a)//(n*b)
    hi = (scale*n*b+n*b+a-1)//(n*b+a)
    for _ in range(90):
        lo = lo*lo//scale
        hi = (hi*hi+scale-1)//scale
    value = lo*Q//scale
    assert hi*Q <= (value+2)*scale
    return value


def sine(a,b):
    """sin(pi a/b) within three units by symmetry and Taylor through degree 25."""
    a %= 2*b
    sign = -1 if a>=b else 1
    a %= b
    a = min(a,b-a)
    scale = Q*10**6
    x = a*scale*PI.numerator//(b*PI.denominator)
    term = value = x
    for i in range(2,25,2):
        term = -term*x*x//(i*(i+1)*scale*scale)
        value += term
    return sign*(value*Q//scale)


@cache
def phase(j,n):
    return sine(j,n),sine(2*j+n,2*n)


@cache
def panel(j):
    """Quadrature on [j/D,(j+1)/D], leaving out 1/D."""
    result = []
    for node,lo,hi in rule():
        x = (j*T+node)*Q//(T*D)
        w = lo*Q//T
        assert hi*Q <= (w+2)*T
        result.append((x,w*exp_neg(F(x*x,2*Q**2))//Q))
    return result


@cache
def rotation(k,n):
    return [phase(k*x,n*T) for x,_,_ in rule()]


@cache
def pieces(j,k,n):
    # Zeroth and first moments, at frequency k/n, relative to the
    # start of panel j. Apply the missing phase in moments().
    s = c = sy = cy = 0
    for (x,w),(u,v) in zip(panel(j),rotation(k,n)):
        s += w*u
        c += w*v
        sy += x*w*u
        cy += x*w*v
    return s//Q,c//Q,sy//Q**2,cy//Q**2


def moments(a,b,k):
    """Endpoint integrals against mode k, all slope cutoffs at once."""
    n = b-a
    y = z = 0
    result = []
    for j in range(a,b):
        while len(result)<FREE and HEIGHTS[len(result)]<=j:
            h = HEIGHTS[len(result)]
            result.append((h*y-D*z)//(D*D*Q))
        s,c,sy,cy = pieces(j,k,n)
        u,v = phase(k*(j-a)%(2*n),n)
        y += u*c+v*s
        z += u*cy+v*sy
    for h in HEIGHTS[len(result):]:
        result.append((h*y-D*z)//(D*D*Q))
    result.append(y//(D*Q))
    return result


@cache
def eigenvalue(k,n):
    return exp_neg((PI*k*D/n)**2)


@cache
def expansion(a,b):
    assert -LIMIT <= a < b <= LIMIT
    return [(eigenvalue(k,b-a),moments(a,b,k))
            for k in range(1,2*(b-a)//D+1)]


@cache
def strip(a,b,i,j):
    """Enclose the weighted passage integral with exterior normals unscaled."""
    if a>=b:
        return 0,0
    total = sum(e*v[i]*v[j] for e,v in expansion(a,b))
    value = 2*D*total//((b-a)*Q**2)
    assert value >= -ERROR
    return max(0,value-ERROR),value+ERROR


@cache
def denominator(i,j):
    # Include two bridge tails outside [-8,8].
    return strip(-LIMIT,LIMIT,i,j)[1]+Q//10**10


def checks():
    assert 2**27*Q < factorial(27)
    assert 4*125*F(27,10)**(-32) < F(1,10**10)
    # Gauss remainder on each analytic panel, radius 1/2.
    assert 16*1000*F(1,4)**32/(33*comb(32,16)**2) < F(1,10**16)
    # Unweighted total = sqrt(pi/2). The area below a zero ceiling
    # on the search has relative mass arcsin(1/3)/pi.
    pi_hi = PI+F(1,10**20)
    lo,_ = strip(-LIMIT,LIMIT,FREE,FREE)
    hi = denominator(FREE,FREE)
    assert 2*lo**2 <= PI*Q**2 and 2*hi**2 >= pi_hi*Q**2
    arc = sum(F(comb(2*k,k),4**k*(2*k+1)*3**(2*k+1)) for k in range(18))
    l,h = strip(-LIMIT,0,FREE,FREE)
    assert F(l,hi) <= arc/pi_hi <= (arc+F(1,9**18))/PI <= F(h+Q//10**10,lo)


if __name__=='__main__':
    checks()
