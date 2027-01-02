"""Check six-cell compression and placement examples. No fit of tail exponents."""
from math import ceil, log
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import zeta


def cost(h, y):
    return len(y)*h**3/12 + y@y/h


def convert(h, y, s, events):
    delta = s**(1/3)/4
    d = ceil(delta/h)
    width = d*h
    whole, tail = divmod(len(y),6*d)
    val = 0.
    count = 0
    marked = 0
    for group in y[:whole*6*d].reshape(whole,6,d):
        packets = group.sum(axis=1)
        contrast = np.sum((packets-packets.mean())**2)/width
        if contrast >= 18*width**3+s or d > 1:
            val += cost(6*width, np.array([packets.sum()]))
            count += 1
        else:
            val += cost(h,packets)
            count += 6
        if contrast < 18*width**3+s:
            assert contrast <= 82*width**3*(1+1e-12)
            marked += 1
            events.add('exceptional' if width<=1 else 'wide')
        else:
            events.add('ordinary')
        events.add('packets' if d>1 else 'single')
    if tail and d==1:
        val += cost(h,y[-tail:])
        count += tail
        events.add('retain_tail')
    elif tail:
        val += cost(tail*h,np.array([y[-tail:].sum()]))
        count += 1
        events.add('merge_tail')
    return val+s*count, cost(h,y)+s*(5+6*marked)


def test_compression():
    rng = np.random.default_rng(92533)
    events = set()
    checks = 0
    for s in np.logspace(-12,0,9):
        for ratio in [1/100, .15, .49, .999, 1, 1.01, 2., 10., 100.]:
            h = s**(1/3)*ratio/4
            d = ceil((s**(1/3)/4)/h)
            for length in [1,5,6*d-1,6*d,6*d+1,12*d-1,19*d+1]:
                for noise in [0.,1e-6,1.,10.]:
                    y = rng.normal(size=length)*np.sqrt(h)*noise
                    lhs,rhs = convert(h,y,s,events)
                    assert lhs <= rhs*(1+1e-10)
                    checks += 1
    assert len(events)==7
    print(checks,'run compression cases passed, including',sorted(events))


def test_placement():
    def w(x):
        return (18*x**3)**(2/3)
    for kernel, expected in [(lambda x:3*x*x*w(x),31/32),
                             (lambda x:w(x)/(3*x*x)**(5/6),1-2**(-4/3))]:
        mass = quad(kernel,.5,1)[0]/quad(kernel,0,1)[0]
        print('Quadratic right-half mass',mass)
        assert abs(mass-expected)<1e-10


def tent_M(t):
    # Integrate the truncated q and the low-density w on each tent exactly.
    z = zeta(6/5)
    a = 2*z*z/zeta(12/5)
    j = int((a/(z*t))**(5/6))
    harmonic = sum(1/i for i in range(1,j+1))
    high = 6/5*((a/z)**(5/6)*harmonic-j*t**(5/6))
    low = 3/5*(j*t**(5/3)+(a/z)**(5/3)*zeta(2,j+1))
    return (2*a)**(2/3)/a*(t**(5/6)*high+low)


if __name__=='__main__':
    test_compression()
    test_placement()
    for t in [1e-2,1e-3,1e-4]:
        y = tent_M(t)
        rho = y/t
        root = brentq(lambda x:tent_M(x)/x-rho,t/2,t*2)
        assert abs(root-t)<1e-10
        # M(t)/(t^(5/6) log(1/t)) should approach a positive constant.
        print('Tent envelope at',t,'normalized',y/(t**(5/6)*log(1/t)))
