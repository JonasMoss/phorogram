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


def kernels(d, l, t):
    # The two scalar products with multipliers A^2 and D*D/6.
    x, y = sorted((l, t))
    h = max(Q(0), d+x-y)
    den = (x*y)**2
    a = 1/y-x/(3*y*y)-(x*d*d/6-d**3/30-h**5/(60*d*d))/den
    b = (x*d*d-d**3/3-h**3/6)/(3*den)
    return a, b


def bernstein(f, a, b):
    # Degree 5 interpolation from six equidistant nodes on [a,b].
    n = 5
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


def check(d, target, l0, rho, k, weight, a, t, r, c):
    assert 0 < d <= a and l0 > d and t > 0
    assert 0 < rho < 1 and 0 < weight < 1 and k > 0
    q = (1-weight)*d/6

    def averages(l):
        x,y = kernels(d,l,d)
        u,v = kernels(d,l,l0)
        return rho*x+(1-rho)*u, rho*y+(1-rho)*v

    x,y = averages(d)
    u,v = averages(l0)
    aa, bb = rho*x+(1-rho)*u, rho*y+(1-rho)*v
    penalty = charge(c, 6*k*k*bb, r)

    def test(l):
        av, bv = averages(l)
        j = (r*r*(1-d/l)-penalty-(d-c)**2)/6 + 2*k*bv-k*k*bb
        m = 2*a-a*a/l + max(Q(0),l+d-2*a)**2/(2*l*(1+1/(t*d))) + t*l*l/12
        lower = 2*av-aa+d*d/12+weight*j+q*(m-d)
        return l*l*(lower-(1+q*t)*target)

    points = sorted({d, 2*d, 2*a-d, l0, max(d,l0-d), l0+d})
    for x,y in zip(points,points[1:]):
        positive(test,x,y)

    def reciprocal(z):
        return z**4*test(1/z) if z else q*t/12

    positive(reciprocal,Q(0),1/points[-1])
    print("Lag bound: floor, risk", d, target, flush=True)


# d, target, l0, rho, k, weight, a, t, r, c
for row in [
    '1.585 .5752 4.1438 .742 .5206 .8162 1.741 .7627 1.4628 1.7905',
    '1.6 .578 4.1852 .7476 .5279 .8242 1.7511 .7744 1.4638 1.801',
    '1.7 .595 4.4658 .7815 .5689 .873 1.8233 .843 1.4789 1.8755',
    '1.8 .615 4.7867 .8129 .6078 .9093 1.8992 .9238 1.4942 1.9525',
    '1.9 .636 5.1577 .8417 .6455 .9361 1.9783 1.0256 1.5089 2.0316',
    '2 .659 5.581 .8674 .6809 .9564 2.0606 1.1541 1.5249 2.113',
    '2.1 .683 6.0731 .8904 .7152 .9713 2.1455 1.331 1.5403 2.1961',
    '2.2 .710 6.6507 .9108 .7485 .9821 2.2326 1.5929 1.5547 2.2809',
    '2.3 .738 7.3342 .9285 .7808 .9895 2.322 2 1.5682 2.3671',
    '2.4 .768 8 .943 .8103 .9933 2.4177 2 1.5847 2.4552',
    '2.5 .799 8 .9544 .8434 .9953 2.5137 2 1.5888 2.5434',
]:
    check(*map(Q,row.split()))
