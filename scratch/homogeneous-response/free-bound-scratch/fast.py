from fractions import Fraction as Q
from functools import lru_cache
from bisect import bisect_right
from math import isqrt, factorial
pl=Q('3.141592653589793238'); ph=Q('3.141592653589793239')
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



S=I.S
rho = I('.99')
pi = I(I(pl).lo, I(ph).hi)
k, c = I('.8028'), I('.62')


def check_curvature():
    # - (sinc^2)'(x) <= 2x/3 - 8x^3/45 + 2x^5/105 for 0 <= x <= 2.
    # Enclose each signed monomial on a mesh.
    for j in range(10000):
        x, y = Q(j, 5000), Q(j+1, 5000)
        assert 2*y/3 - 8*x**3/45 + 2*y**5/105 < Q('.55')
    second = I('.30') + I('2.56')/6
    assert (I('.55')*pi*rho*rho*second/2).hi < c.lo


def spectral_values(u):
    x = pi*rho*u/2
    xx = x*x
    # sinc and cosine, including a bracket for the alternating tails.
    b = co = I(1)
    for j in range(14, 0, -1):
        b = 1-xx*b/(2*j*(2*j+1))
        co = 1-xx*co/(2*j*(2*j-1))
    assert xx.hi < 3*S
    b, co = I(b.lo-1, b.hi), I(co.lo-1, co.hi)
    a = I('.94')-I('.64')*u*u*u*u
    # p = x cot x, p(2x) by duplication.
    p = co/b
    p2 = (2*co*co-1)/(b*co)
    slope = (1-b*co)/(x*b*b) if u.lo else I(0)
    return a, b*b, 1-co*co, slope, p*p-(1+p2)/2


def spectral_bounds(n):
    # Enclose monotone factors by their two endpoint intervals.
    assert Q(3**15, factorial(30)) < Q(1, S)
    T = base = derivative = variance = odd = even = I(0)
    left = spectral_values(I(0))
    for j in range(1, n+1):
        u = I(Q(j, n))
        right = spectral_values(u)
        a, b2, sin2, slope, diag = [
            I(min(x.lo, y.lo), max(x.hi, y.hi)) for x, y in zip(left, right)]
        left = right
        T += a*b2
        base += (2*a-a*a)*b2
        panel = I(I(Q(j-1, n)).lo, u.hi)
        derivative += panel*panel*panel*panel*b2
        variance += 4*a*a*sin2
        odd += a*a*b2*slope*slope/4
        even += a*a*b2*diag
    derivative = 2*rho*(I('.30')*left[1]+I('2.56')*derivative/n)
    assert derivative.lo > k.hi
    return tuple(rho*v/n for v in (T, base, variance, odd, even))


def hat_weights(rate, end):
    # Integrals of piecewise linear basis functions against the normal law.
    half = [I(0) for _ in range(end*rate+1)]
    e, f = gauss_tail(Q(0))
    for j in range(1, len(half)):
        g, h = gauss_tail(Q(j, rate))
        p, m = (f-h)/(2*half_normal), (e-g)/(2*half_normal)
        half[j-1] += j*p-rate*m
        half[j] += rate*m-(j-1)*p
        e, f = g, h
    assert min(w.lo for w in half) >= 0
    return half


def gap_cost(t, T, even, odd, weights, rate, end):
    # Convex in x, convex in y after adding 6*odd*y^2.
    xs = [(2*w, 2*T-k+even*i*i/(rate*rate)) for i, w in enumerate(weights)]
    total = I(0)
    sigma = odd.sqrt()
    for j in range(-end*rate, end*rate+1):
        y = t/6-sigma*j/rate
        q = 6*y*y
        wy = weights[abs(j)]*(2 if j == 0 else 1)
        total += wy*sum(wx*I(0, max(0, a.hi-q.lo)) for wx, a in xs)
    total += 6*odd/(4*rate*rate)
    # Outside the square, drop the negative square, use a union bound.
    e, f = gauss_tail(Q(end))
    total += (2*(2*T-k)*f+even*(2*f+end*e))/half_normal
    return total


def check_wide():
    check_curvature()
    T, base, variance, odd, even = spectral_bounds(16384)
    assert base.lo > I('.73607').hi and (2*T-k).lo > 0
    assert all(x.hi < I(y).lo for x, y in zip(
        (T, variance, odd, even), ('.65377', '1.054', '.04018', '.17406')))
    rate, end = 32, 6
    weights = hat_weights(rate, end)
    for d, target, first, second in [
        ('2.56', '.8267', '.01520', '.00242'),
        ('2.57', '.8302', '.01458', '.00225'),
    ]:
        d = I(d)
        t = (d*d*d).sqrt()
        cost = gap_cost(t, T, even, odd, weights, rate, end)
        sd = variance.sqrt()
        z = Q(((t-2*c.sqrt())/sd).lo*1000//S, 1000)
        e, f = gauss_tail(z)
        extra = k/c.sqrt()*sd*(e-I(z)*f)/(2*half_normal)
        risk = (d*d*d/12+base-cost-extra)/d
        assert cost.hi < I(first).lo and extra.hi < I(second).lo
        print('Inverse average: floor, risk lower bound (millionths)',
              d.lo*10**6//S, risk.lo*10**6//S)
        assert risk.lo > I(target).hi


bounds=globals()
k, c = I(".8273"), I(".641")


def panel_values(u):
    a, b2, sin2, h, diag = bounds["spectral_values"](u)
    return a + I(".03"), b2, sin2, h, diag


def spectrum(n):
    # The old proof of -(sinc^2)' <= .55 applies. The atom of the filter's
    # mixing law at 1 now has mass .33 instead of .30.
    second = I(".33") + I("2.56")/6
    assert (I(".55")*pi*rho*rho*second/2).hi < c.lo
    T = base = derivative = variance = odd = even = I(0)
    left = panel_values(I(0))
    for j in range(1, n+1):
        u = I(Q(j, n))
        right = panel_values(u)
        a, b2, sin2, slope, diag = [
            I(min(x.lo, y.lo), max(x.hi, y.hi)) for x, y in zip(left, right)]
        left = right
        T += a*b2
        base += (2*a-a*a)*b2
        panel = I(I(Q(j-1, n)).lo, u.hi)
        derivative += panel*panel*panel*panel*b2
        variance += 4*a*a*sin2
        odd += a*a*b2*slope*slope/4
        even += a*a*b2*diag
    derivative = 2*rho*(I(".33")*left[1]+I("2.56")*derivative/n)
    assert derivative.lo > k.hi
    return tuple(rho*v/n for v in (T, base, variance, odd, even))


# Keep the component of the odd quadratic form along the linear term.
def odd_projection(n, odd):
    # p(j*Omega/(2*n)) for 0 <= j <= 2*n, via duplication.
    plow, phigh = [], []
    mass, slope, weight = [], [], []
    for i in range(2*n+1):
        a, b2, _, h, diag = panel_values(I(Q(i, 2*n)))
        x = pi*rho*I(Q(i, 4*n))
        p2 = 2*(I(1)/b2-x*x-diag)-1
        plow.append(p2.lo)
        phigh.append(p2.hi)
        if i % 2 == 0:
            r = rho*a*a*b2/n
            if i:
                mass.append(I(r.lo, prev.hi))
                slope.append(I(last.lo, h.hi)/2)
                weight.append(mass[-1]*slope[-1])
            prev, last = r, h
    # K(x,y) = (p(x-y)-p(x+y))/2 is increasing in both variables.
    # Use integer products until the end of each row.
    lower, upper = I(0), I(0)
    frob = 0
    assert min(w.lo for w in weight) >= 0
    for i in range(n):
        a = sum(w.lo*(plow[abs(i-j)]-phigh[i+j]) for j,w in enumerate(weight))
        b = sum(w.hi*(phigh[abs(i-j)]-plow[i+j+2]) for j,w in enumerate(weight))
        # Upper-right endpoint for the nonnegative even kernel.
        frob += mass[i].hi*sum(w.hi*(2*phigh[i+1]*phigh[j+1]-
                        S*(plow[abs(i-j)]+plow[i+j+2]))**2 for j,w in enumerate(mass))
        inner = I(a//(2*S), -((-b)//(2*S)))
        lower += inner*weight[i]
        diff = inner-I('.3039')*slope[i]
        upper += mass[i]*diff*diff
    D, sigma2 = lower/odd, upper/odd
    return D, sigma2.sqrt(), I(Q(frob,4*S**6)).sqrt()


def projected_cost(t,T,even,odd,D,sigma,M,weights,rate,end):
    # Supremum in the scales of the two independent, symmetric linear terms.
    # Integrate the positive part against the product of linear hat functions.
    # For each y,z only a tail of the x^2,w^2 grid contributes.
    assert M.hi < even.hi < 2*M.hi
    vals = sorted((M.hi*i*i+(even.hi-M.hi)*j*j,4*wi.hi*wj.hi)
                  for i,wi in enumerate(weights) for j,wj in enumerate(weights))
    xs = [-(-v//(rate*rate)) for v,_ in vals]
    tail = [0]*(len(xs)+1)
    second = [0]*(len(xs)+1)
    for i in reversed(range(len(xs))):
        tail[i] = tail[i+1]+vals[i][1]
        second[i] = second[i+1]+vals[i][1]*xs[i]
    signs = [(j, weights[abs(j)].hi*(2 if j == 0 else 1))
             for j in range(-end*rate,end*rate+1)]
    total = 0
    for j,wj in signs:
        y = I(Q(j,rate))
        row = 2*T-k-t*t/6-2*t*odd.sqrt()*y-I(D.lo,D.lo)*y*y
        mult = -2*I(sigma.hi,sigma.hi)*y/rate
        for l,wl in signs:
            c0 = (row+mult*l).hi
            i = bisect_right(xs,-c0)
            total += wj*wl*(tail[i]*c0+second[i])
    cost = I(Q(total,S**5))+I(D.lo,D.lo)/(4*rate*rate)
    # Off the cube, integrand <= 2*(1+x*x+w*w+y*y+z*z).
    assert (2*T-k).hi < S and even.hi < S and sigma.hi < S
    assert (2*t*odd.sqrt()).hi < 2*S and D.lo > 0
    e, f = gauss_tail(Q(end))
    return cost+8*(5*f+end*e)/half_normal


def projected_check():
    T, base, variance, odd, even = spectrum(16384)
    D, sigma, M = odd_projection(1536, odd)
    assert base.lo > I(".74233").hi and T.hi < I(".67685").lo
    assert variance.hi < I("1.14").lo and odd.hi < I(".04358").lo
    assert even.hi < I(".19435").lo and M.hi < I(".16674").lo
    assert D.lo > I(".3019").hi and sigma.hi < I(".03934").lo
    rate, end = 32, 6
    weights = bounds["hat_weights"](rate, end)
    for floor, target, first, second in [
        ("2.546", ".8256", ".01351", ".00200"),
        ("2.55", ".8270", ".01326", ".00194"),
        ("2.56", ".8304", ".01267", ".00182"),
    ]:
        d = I(floor)
        t = (d*d*d).sqrt()
        cost = projected_cost(t, T, even, odd, D, sigma, M, weights, rate, end)
        sd = variance.sqrt()
        z = Q(((t-2*c.sqrt())/sd).lo*1000//S, 1000)
        e, f = gauss_tail(z)
        # Monotonicity of T halves the slope of the ramp for shortfalls.
        extra = k/c.sqrt()*sd*(e-I(z)*f)/(4*half_normal)
        risk = (d*d*d/12+base-cost-extra)/d
        print("Projected bound: floor, charges and lower risk in millionths",
              floor, -(-cost.hi*10**6//S), -(-extra.hi*10**6//S), risk.lo*10**6//S)
        assert cost.hi < I(first).lo and extra.hi < I(second).lo
        assert risk.lo > I(target).hi


projected_check()
