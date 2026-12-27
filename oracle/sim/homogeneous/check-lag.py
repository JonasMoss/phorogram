"""Rational checks for the lag and jump test in bin-response.md."""
from fractions import Fraction as Q
from math import comb, isqrt

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')


def charge(c, variance, r):
    # Upper bound E(r^2 - (c+sZ)^2)_+, s=sqrt(variance).
    scale = 10**9
    s = Q(isqrt(int(variance*scale**2)), scale)
    assert s > 0 and c > r > 0
    a, b = (c-r)/s, (c+r)/s
    assert 0 < a < b < 11

    # Integrate the degree 240 Taylor upper bound in z^2/2.
    def primitive(x):
        v = 0
        for j in range(240, -1, -1):
            w = (r*r-c*c)/(2*j+1)+2*c*s*x/(2*j+2)-s*s*x*x/(2*j+3)
            v = w-v*x*x/(2*(j+1))
        return x*v

    # Rounding s down costs at most 2r / scale since E|Z| < 1.
    density = Q('.398942281')
    assert density**2 * 2 * Q('3.14159265') > 1
    val = density*(primitive(b)-primitive(a))+2*r/scale
    return Q(-(-val*scale//1), scale)


def gap_charge(variance, y):
    # Upper bound E(-y-S)_+^2 by rounding the standard deviation up.
    scale = 10**9
    sd = Q(isqrt(int(variance*scale**2))+1, scale)
    x = y/sd
    assert 0 < x < 4
    e = mass = 0
    for i in range(49, -1, -1):
        e = 1-e*x*x/(2*(i+1))
        mass = Q(1, 2*i+1)-mass*x*x/(2*(i+1))
    density = Q('.3989422')
    assert 2*Q('3.141593')*density**2 < 1 and min(mass,e) > 0
    v = (sd**2+y*y)*(Q(1,2)-density*x*mass)-sd*y*density*e
    return Q(-(-v*scale//1), scale)


def paired_gain(d, l0, rho, k, cap, variance):
    # Covariances of k*DH on the half-lag grid.
    filters = [(d,rho), (l0,1-rho)]
    def triangle(i, j, u):
        shifts = [(-1,1), (0,-2), (1,1)]
        return sum(a*b*max(0,u+x*i+y*j)**3 for x,a in shifts
                   for y,b in shifts)/(6*i*i*j*j)

    def cov(u):
        return sum(a*b*triangle(i,j,u) for i,a in filters for j,b in filters)

    b0,b1,b2,b3,b4 = (cov(i*d/2) for i in range(5))
    c0, c1, c2 = k*k*2*(b0-b2), k*k*(b1-b3), k*k*(2*b2-b0-b4)
    assert c0 == variance
    scale = 10**9
    def root(x):
        return isqrt(int(x*scale**2))
    a, b = root((3*c0+c2-4*c1)/2), root((c0-c2)/2)
    # First quadrant in two sectors, t = tan(angle) in [0,1].
    n = 256
    total = 0
    for x,y in [(a,b), (b,a)]:
        for i in range(n):
            r = max(0, x*n-(y+1)*(i+1), y*i-(x+1)*n)
            if not r:
                continue
            den = n*n+(i+1)**2
            q = Q(r*r, 2*scale**2*den)
            v = 1
            for j in range(12,0,-1):
                v = 1+cap*v/(q*j)
            total += (q*(1-1/v)*n*scale//den)
    return 2*Q(total,scale)/Q('3.141593')


def kernels(d, l, t):
    # The two scalar products with multipliers A^2 and D*D/6.
    x, y = sorted((l, t))
    h = max(Q(0), d+x-y)
    den = (x*y)**2
    a = 1/y-x/(3*y*y)-(x*d*d/6-d**3/30-h**5/(60*d*d))/den
    b = (x*d*d-d**3/3-h**3/6)/(3*den)
    return a, b


def bernstein(f, a, b):
    # Degree 7 interpolation from eight equidistant nodes on [a,b].
    n = 7
    p = [Q(0)]*(n+1)
    for i in range(n+1):
        v = [f(a+(b-a)*i/n)]
        for j in range(n+1):
            if i == j:
                continue
            v = [(r*(n-j)-s*j)/(i-j) for r,s in zip([0]+v, v+[0])]
        p = [r+s for r,s in zip(p,v)]
    return [x/comb(n,i) for i,x in enumerate(p)]


def positive(f, a, b, depth=14):
    if min(bernstein(f,a,b)) > 0:
        return
    assert depth > 0, (a,b)
    m = (a+b)/2
    positive(f,a,m,depth-1)
    positive(f,m,b,depth-1)


def check(d, target, l0, rho, k, weight, a, t, r, c, level, h, cap):
    assert 0 < d <= a and l0 > d and t > 0
    assert 0 < rho < 1 and 0 < weight < 1 and k > 0
    assert 0 < level < d and h > 0 and cap > 0
    q = (1-weight)*d/6

    def averages(l):
        x,y = kernels(d,l,d)
        u,v = kernels(d,l,l0)
        return rho*x+(1-rho)*u, rho*y+(1-rho)*v

    x,y = averages(d)
    u,v = averages(l0)
    aa, bb = rho*x+(1-rho)*u, rho*y+(1-rho)*v
    penalty = charge(c, 6*k*k*bb, r)
    gain = paired_gain(d, l0, rho, k, cap, 6*k*k*bb)
    cost = gap_charge(6*bb, level)/(2*h)

    def test(l):
        av, bv = averages(l)
        j = ((r*r-cap)*(1-d/l)+gain-penalty-(d-c)**2)/6 + 2*k*bv-k*k*bb
        m = 2*a-a*a/l + max(Q(0),l+d-2*a)**2/(2*l*(1+1/(t*d))) + t*l*l/12
        lower = 2*av-aa+d*d/12+weight*j+q*(m-d)
        gap = l-d
        den = 1+h*gap**2/(5*d*d)
        ramp = (1-level/d)**2*gap**3/(12*l*den)
        return den*l*l*(lower+ramp-cost-(1+q*t)*target)

    points = sorted({d, 2*d, 2*a-d, l0, max(d,l0-d), l0+d})
    for x,y in zip(points,points[1:]):
        positive(test,x,y)

    def reciprocal(z):
        return z**6*test(1/z) if z else q*t*h/(60*d*d)

    positive(reciprocal,Q(0),1/points[-1])
    print("Lag bound: floor, risk", d, target, flush=True)


# d, target, l0, rho, k, weight, a, t, r, c, level, h, cap
for row in [
    '1.552 .581 3.40643 .54185 .62958 .9885 1.71156 .87182 1.42251 1.75682 .45716 2.04484 .01882',
    '1.6 0.589 3.426785 0.560922 0.647072 0.992378 1.727907 0.972717 1.428234 1.791798 0.486412 2.10188 0.021695',
    '1.7 0.606 3.575111 0.614248 0.682752 0.995759 1.812089 1.107689 1.440599 1.867611 0.558292 2.26044 0.029445',
    '1.8 0.626 3.70105 0.662546 0.718702 0.998027 1.882665 1.38126 1.44901 1.94469 0.62544 2.419574 0.038898',
    '1.9 0.647 3.84161 0.709878 0.754273 0.999183 1.955402 1.893862 1.454866 2.023663 0.69096 2.596003 0.050453',
    '2 0.669 4.000763 0.755597 0.789066 0.999728 2.032598 3.034873 1.458804 2.104604 0.756276 2.781011 0.064287',
    '2.1 0.693 4.18971 0.799555 0.822755 0.999908 2.102171 4.925122 1.461231 2.187488 0.820356 2.99707 0.080583',
    '2.2 0.719 4.436004 0.841173 0.855496 0.999951 2.200319 5.045965 1.4623 2.272231 0.882355 3.243744 0.099594',
    '2.3 0.747 4.748711 0.87765 0.887439 0.999999 2.3 1.0 1.463405 2.358931 0.976302 3.033612 0.120993',
    '2.4 0.776 5.290148 0.912689 0.917574 0.999999 2.4 1.0 1.462461 2.447127 1.029806 3.378751 0.145757',
    '2.5 0.808 6.168442 0.941287 0.946516 0.999999 2.5 1.0 1.460812 2.536938 1.083065 3.746781 0.173522',
]:
    check(*map(Q,row.split()))
