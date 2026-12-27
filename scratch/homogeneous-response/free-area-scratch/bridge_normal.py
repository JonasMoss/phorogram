"""Rational bounds for the window comparators in homogeneous-gap.md."""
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
