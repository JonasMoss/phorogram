"""Rational bounds for the area and window comparators in homogeneous-gap.md."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

pl = Q('3.141592653589793238')
ph = pl+Q(1, 10**18)


class I:
    __slots__ = ('lo', 'hi')
    S = 10**22

    def __init__(self, lo, hi=None):
        if hi is None:
            x = Q(lo)*self.S
            self.lo, self.hi = x//1, -((-x)//1)
        else:
            self.lo, self.hi = lo, hi
        assert type(self.lo) is int and type(self.hi) is int and self.lo <= self.hi

    def __add__(self, y):
        if not isinstance(y, I):
            y = I(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int) and y >= 0:
            return I(self.lo*y, self.hi*y)
        if not isinstance(y, I):
            y = I(y)
        p = (self.lo*y.lo, self.hi*y.lo, self.lo*y.hi, self.hi*y.hi)
        return I(min(p)//self.S, -((-max(p))//self.S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, int) and y > 0:
            return I(self.lo//y, -((-self.hi)//y))
        if not isinstance(y, I):
            y = I(y)
        assert y.lo > 0
        return self * I(self.S**2//y.hi, -((-self.S**2)//y.lo))

    def sqrt(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*self.S), isqrt(self.hi*self.S)+1)


# e(x) and J(x) = integral of e from x to infinity, x nonnegative.
@lru_cache(None)
def gauss_tail(x):
    assert 0 <= x <= 9
    a = b = power = Q(1)
    for j in range(1, 181):
        power *= -x*x/(2*j)
        a += power
        b += power/(2*j+1)
    assert power < Q(1, 10**25)
    e = I(I(a-power).lo, I(a).hi)
    integral = I(I(x*(b-power/361)).lo, I(x*b).hi)
    return e, half_normal-integral


half_normal = (I(I(pl).lo, I(ph).hi)/2).sqrt()


def normal_grid(rate):
    # Symmetric mean-preserving contraction. Collapse the remaining mass to 0.
    pairs = []
    for j in range(5*rate):
        x, y = Q(j, rate), Q(j+1, rate)
        ex, fx = gauss_tail(x)
        ey, fy = gauss_tail(y)
        p = (fx-fy)/(2*half_normal)
        u = (ex-ey)/(fx-fy)
        pairs.extend([(s*u.lo, p.lo) for s in (-1, 1)])
    rest = I.S-sum(p for _, p in pairs)
    assert rest > 0 and min(p for _, p in pairs) > 0
    return pairs + [(0, rest)]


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


# Homogeneous-gap §8. Common mesh for the lower bound on the spacing cost.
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
