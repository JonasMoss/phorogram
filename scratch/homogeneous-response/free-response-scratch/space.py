from functools import lru_cache
"""Exact checks for bin-response.md, homogeneous-gap.md and knot-tilt.md."""
from fractions import Fraction as Q
from math import comb, isqrt

# Round outwards on a fixed denominator.
scale=10**20
def down(x):
    return Q(x.numerator*scale//x.denominator,scale)
def up(x):
    return -down(-x)
def root(x):
    return Q(isqrt(x.numerator*scale**2//x.denominator),scale)
def expneg(x,upper):
    # 1-u <= exp(-u) <= 1/(1+u)
    u=x/2**30
    assert 0<=u<1
    rnd=up if upper else down
    v=rnd(1/(1+u) if upper else 1-u)
    for _ in range(30):
        v=rnd(v*v)
    return v
@lru_cache(None)
def survival(b):
    # Maximise over four two-line barriers. phi(0) > .39894.
    best = Q(0)
    for s in map(Q, ('.6', '.8', '1', '1.2')):
        T = s*s
        if b+2*T <= 0:
            continue
        q = (b+4*T)*s
        mills = q*(q*q+5)/(q**4+6*q*q+3)
        # Lower polynomial for the integral from 0 to 1 of exp(-a*x^2).
        a = b*b*T/2
        val, term = Q(1), Q(1)
        for j in range(1, 12):
            term *= -a/j
            val += term/(2*j+1)
        if val >= 0:
            best = max(best, b+2*Q('.39894')*(
                b*b*s*val + (b+4*T)*expneg(a, False)*mills))
    return down(best)


def exponential(x):
    return expneg(-x, False) if x <= 0 else 1+x+x*x/2


h = Q('.8')
mesh = 32
step = Q(1, mesh)
assert 2*Q('3.1416')*Q('.39894')**2 < 1
assert 8*Q('.6266')**2 < Q('3.14159') < Q('3.1416') < 8*Q('.6267')**2


@lru_cache(None)
def pair_weight(i):
    # Use z in [a,b], centred location in [x,x+step], doubling by symmetry.
    a, b = i*step, (i+1)*step
    q = a-h
    area = Q('.6266')*root(a) if b < h else Q('.6267')*(root(b)+Q(1, scale))
    exponent = -(b-h)*area-b*max(q*q, (b-h)**2)/24-b*h*h/12
    total = Q(0)
    for j in range(50):
        x = j*step
        total += (survival(q/2-x-step)*survival(q/2+x)
                  * exponential(-b*(x+step)**2/2))
    return down(step**2*h*Q('.39894')*root(a)*exponential(exponent)*total/2)


def spacing(width):
    return sum(pair_weight(i)*(width-(i+1)*step) for i in range(width//step))
if __name__=='__main__':
 u=Q('1.32')
 for d in ['.5','1','1.25','1.5','1.58','1.75','1.8','1.9','2','2.1','2.2','2.25','2.3','2.4','2.5','2.55','2.56','2.57']:
  saving=u*spacing(Q(d)/u**2)
  print(d,float(saving),8.35-float(saving)/.095)
