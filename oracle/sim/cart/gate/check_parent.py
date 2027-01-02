"""Independent floating-point checks of the collar and probe integrals.
These diagnostics are not used to compute the integer bound.
"""
from math import pi, sqrt
import numpy as np
from scipy.special import ndtr
import collar
import probe
import parent

NODES, WEIGHTS = np.polynomial.legendre.leggauss(64)


def phi(t):
    return np.exp(-t*t/2)/sqrt(2*pi)


def integrate(a,b,fn):
    return (b-a)/2*np.dot(fn((a+b)/2+NODES*(b-a)/2),WEIGHTS)


def check_wall():
    """Compare the integer slope with the real-valued cell upper bound."""
    count = 0
    for i in range(4*parent.LOW//3,parent.END):
        for j in range(i//4,i//2+1):
            k = i-j
            index = parent.wall(i,j,5)
            if index==len(collar.WALLS):
                continue
            slope = collar.WALLS[index]/collar.D
            coef = 1/max(0.5,(k-1)/i)-1.75
            signal = ((k+(1 if coef>=0 else -1))/parent.N)**1.5/4
            ref = 1.25/(4*sqrt(j/(i+1)))+signal*coef/2
            assert slope >= ref-1e-14,(i,j,slope,ref)
            count += 1
    print('checked',count,'rounded slope bounds',flush=True)


def check_collar():
    count = 0
    for k in range(-3*collar.D,4*collar.D+2):
        c = k/collar.D
        for slope,(lo,hi) in zip(collar.WALLS,collar.column(k)):
            h = slope/collar.D

            def density(y):
                v = 1 if c>4 else (ndtr((3*c-y)/sqrt(6))
                       -np.exp(-2*c*(c-y)/3)*ndtr((c+y)/sqrt(6)))
                return (h-y)*phi(y/sqrt(.75))/sqrt(.75)*v

            value = integrate(-12,min(c,h),density)
            assert lo <= value*collar.Q <= hi,(k,h,lo,hi,value)
            count += 1
    print('checked',count,'collar integrals',flush=True)


def removed(t,c,cut,h):
    """Integrate each conditional endpoint analytically by reflection.
    Only the ordinate at the interior probe needs numerical quadrature."""
    def lhs(z):
        var = (t-1)/t
        cap = min(c,h)

        def first(m):
            x = (cap-m)/sqrt(var)
            return (h-m)*ndtr(x)+sqrt(var)*phi(x)

        return first(z/t)-np.exp(-2*c*(c-z)/t)*first((2*c-z)/t)

    def rhs(z):
        var = (3-t)/(4-t)
        return (ndtr((c-z/(4-t))/sqrt(var))
                -np.exp(-2*c*(c-z)/(4-t))*ndtr((c-(2*c-z)/(4-t))/sqrt(var)))

    sigma = sqrt(t*(4-t)/4)
    return integrate(cut,c,lambda z: phi(z/sigma)/sigma*lhs(z)*rhs(z))


def check_probes():
    count = 0
    for s in probe.TIMES:
        for i,row in enumerate(probe.grid(s)):
            for j,masses in enumerate(row):
                for h,m in zip(collar.WALLS,masses):
                    if m>0:
                        actual = removed(s/8,i/probe.G,j/probe.G,h/collar.D)
                        assert m/collar.Q <= actual+1e-12,(s,i,j,h,m,actual)
                        count += 1
    print('checked',count,'positive probe lower sums')


if __name__ == '__main__':
    check_wall()
    check_collar()
    check_probes()
