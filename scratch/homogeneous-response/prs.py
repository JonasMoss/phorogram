"""Exact checks for bin-response.md, homogeneous-gap.md and knot-tilt.md."""
from fractions import Fraction as Q
from math import comb, isqrt

def P(y):
    return 1-y/12+y*y/360-y**3/20160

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

pi_lo, pi_hi = Q('3.14159'), Q('3.14160')


def sqrt_up(x):
    return root(x)+Q(1, scale)


def certify(poly, lo, hi, panels):
    n = len(poly)-1
    for j in range(panels):
        w = (hi-lo)/panels
        x = lo+j*w
        power = [w**i * sum(poly[k]*comb(k, i)*x**(k-i) for k in range(i, n+1))
                 for i in range(n+1)]
        assert all(sum(power[i]*Q(comb(k, i), comb(n, i)) for i in range(k+1)) > 0
                   for k in range(n+1))

# Bin-response §5, increasing the first derivative penalty on long bins.
def clipped_count():
    t, s, c, penalty, mu = map(Q, ('.44','1.42','.648','3.18','.358'))
    long, clip, split = Q('1.55'), Q('.338'), Q('4.24')
    r = Q('.8270')
    cost = variance = Q(0)
    trace = [Q(0)]*7
    for i in range(96):
        left, right = Q(i, 64), Q(i+1, 64)
        x = (left+right)/2
        alpha = down(P((Q('2.9')*x)**2)/(1+t*x**2+s*x**4))
        assert 0 <= alpha <= 1
        moments = [(right**(j+1)-left**(j+1))/(j+1) for j in range(7)]
        cost += alpha**2*(moments[0]+t*moments[2]+s*moments[4])/pi_lo
        variance += alpha**2*moments[2]/pi_lo
        for k, coeff in enumerate([1, -Q(1, 12), Q(1, 360), -Q(1, 20160)]):
            trace[2*k] += 2*alpha*coeff*moments[2*k]/(pi_hi if coeff > 0 else pi_lo)
    z = Q('2.21')
    assert clip**2 > z*z*variance and 2*pi_lo*Q('.399')**2 > 1
    tail = 4*variance*z/(1+z*z)*Q('.399')*expneg(z*z/2, True)
    assert tail < Q('.0013')
    cost += (long-t)*tail

    def poly(u, response):
        A, B = 2520*s, 60*u
        denom = [A, 0, B+A/(12*u), 0, 1+B/(12*u)]
        out = [Q(0)]*(len(response)+5)
        for j, q in enumerate(denom):
            out[j] += penalty*q
            out[j+1] -= (c*c/u+cost+r+penalty*mu+(u-t)*clip**2)*q
            for k, f in enumerate(response):
                out[j+1+k] += f*q
        out[3] += A*(1+c/u)**2/12
        out[5] += B*(1+c/u)**2/12
        return out

    cutoff = Q('7.09')
    certify(poly(t, trace), Q(0), split, 80)
    certify(poly(long, trace), split, cutoff, 60)
    certify(poly(long, [0])[::-1], Q(0), 1/cutoff, 12)
    print('Bin density under risk .8270 exceeds .358')


clipped_count()
