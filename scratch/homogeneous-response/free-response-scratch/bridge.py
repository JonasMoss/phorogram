from functools import lru_cache
"""Exact checks for bin-response.md, homogeneous-gap.md and knot-tilt.md."""
from fractions import Fraction as Q
from math import comb, isqrt

pl = Q('3.141592653589793238')
ph = pl+Q(1, 10**18)

# A window of length one with endpoint information. All bounds below
# use scaled integer intervals. No floating-point decisions certify a bound.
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


def bridge_tails(b, x):
    e, j = gauss_tail(x)
    first = x*e+j
    second = (x*x+2)*e
    one = (e+b*j)/2
    mixed = (first+b*e)/2
    two = one-(second/3-b*b*e-(x**3/3-b*b*x)*j)/4
    return e, first, second, one, mixed, two


def bridge_cells(b):
    start = abs(b)
    assert start*8 == int(start*8)
    left = bridge_tails(b, start)
    norm = left[0]
    for i in range(int(start*8)+1, 54):
        right = bridge_tails(b, Q(i, 8)) if i <= 52 else [I(0)]*6
        prob, c, cc, p, cp, pp = [(x-y)/norm for x, y in zip(left, right)]
        left = right
        c, cc, p, cp, pp = [x/prob for x in (c, cc, p, cp, pp)]
        mean = (c+b)/2
        yield prob, mean, p, (cc-c*c)/4, pp-p*p, (cp-c*p)/2, (p*p*p/pp).sqrt()


# W is convex, nonnegative and 20-Lipschitz. Linear interpolation on
# [-5,5] at step 1/8, extended linearly at both ends.
rate = 8
size_w = 10*rate+1
S = I.S
ga = normal_grid(4)
za = normal_grid(4)
drifts = [Q(k, 4) for k in [-16, -12, -10, *range(-8, 5), 6, 8, 12]]


def bridge_action(s, b, z, cells):
    # Collect the quadratic in y and the linear operator on W values.
    v = z-s*b
    aa = dd = ff = cross = length = cube = I(0)
    weights = [0]*size_w
    for prob, m, p, vm, vu, mu, sigma in cells:
        x = s*m+v*p
        vx = vm+v*v*vu+2*s*v*mu
        xu = s*mu+v*vu
        h = 1+p
        inv = I(1)/h
        a = inv+vu*inv*inv/2
        aa += prob*a
        dd += prob*(2*a*x-xu*inv)
        ff += prob*(a*x*x-xu*x*inv+vx+((z-x)*(z-x)+p)/2)
        cross += prob*(2*p*z-h*x-xu)
        cube += prob*(h*h*h+(4+2*p)*vu)/12
        length += prob*h
        # Lower bound for E W. Use lower cell mass, then pay for
        # replacing z-x by its lower endpoint and rounding the argument.
        q = z-x
        ff -= prob*I(20*(q.hi-q.lo+1), 20*(q.hi-q.lo+1))
        for g, pg in ga:
            loc = rate*(q.lo+sigma.lo*g//S+5*S)
            i = min(max(loc//S, 0),size_w-2)
            offset = loc-i*S
            wt = pg*prob.lo
            weights[i] += wt*(S-offset)
            weights[i+1] += wt*offset
    return aa, dd, ff, cross, length, cube, weights


def make_actions():
    actions = [[] for _ in za]
    for b in drifts:
        cells = list(bridge_cells(b))
        for i, (z, _) in enumerate(za):
            for sign in (-1, 1):
                actions[i].append(bridge_action(sign, b, I(z, z), cells))
    return actions


def quadratic_min(a, b, c, left, right):
    assert a > 0
    if left is not None and 2*a*left >= -b:
        return a*left*left+b*left+c
    if right is not None and 2*a*right <= -b:
        return a*right*right+b*right+c
    return c-b*b/(4*a)


def bellman_bound(actions, t, price, target):
    # Construct W by iteration. Only the final all-state check is used.
    # loss pays for rounding the linear coefficient at either sign of y.
    polys = []
    for row in actions:
        poly = []
        for aa, dd, ff, cross, length, cube, weights in row:
            d = dd+t*length
            f = ff+t*cross-t*t*cube-target*length-price
            loss = d.hi-d.lo
            poly.append((aa.lo-S//2-loss, d.lo, f.lo-loss, weights))
        polys.append(poly)
    center = size_w//2
    w = [50*S]*size_w

    def returns():
        # Interpolation weights include two masses and one offset (scale S**3).
        return [[(a, b, c+sum(x*v for x,v in zip(weights, w))//S**3)
                 for a, b, c, weights in row] for row in polys]

    for _ in range(10):
        values = returns()
        nxt = [sum(p*max((a*j+rate*b)*j+rate*rate*c for a, b, c in row)
                   for row, (_, p) in zip(values, za))//(S*rate**2)
               for j in range(-center,center+1)]
        w = [50*S+v-nxt[center] for v in nxt]
    slopes = [rate*(v-u) for u,v in zip(w,w[1:])]
    assert slopes == sorted(slopes)
    assert -20*S <= slopes[0] <= 0 <= slopes[-1] <= 20*S and min(w) >= 0
    values = returns()
    margin = []
    for i,slope in enumerate(slopes):
        j = 2*(i-center)+1

        def evaluate(poly):
            a, b, c = poly
            return (a*j+2*rate*b)*j+4*rate**2*c

        coeff = [0, 0, 0]
        for row, (_, p) in zip(values, za):
            for k, v in enumerate(max(row, key=evaluate)):
                coeff[k] += p*v
        a, b, c = [Q(v, S**2) for v in coeff]
        l = Q(i-center, rate)
        margin.append(quadratic_min(a, b-Q(slope, S), c+(slope*l-w[i])/S,
                                     l if i else None,
                                     l+Q(1,rate) if i<len(slopes)-1 else None))
    return min(margin)


actions = make_actions()


def check_bridge(t, p, target):
    margin = bellman_bound(actions, t, I(p), I(target))
    assert margin > 0, (t.lo, p, target, margin)
    print('Bridge t (millionths), price, score, margin (millionths)',
          t.lo*10**6//S, p, target, margin*10**6//1)


# Homogeneous-gap §10. Test at the top price and interpolate the stretch.
