"""Outward-rounded proof of the upper bound in brownian-constant.md section 3b.

Requires python-flint (tested with 0.9.0). Each subinterval is enclosed
by an Arb ball including its endpoints. No sampled quadrature values.
"""
from flint import arb, ctx

ctx.prec = 100
pi = arb.pi()
one = arb(1)
z = 1 - 8/(3*pi)


def lower(t):
    """Lower bound for the tilt, with t the excursion duration."""
    x = t*(2+(1-z)*t+(t/pi)**2).sqrt()
    # a(x) = 3 integral of the Green kernel, at most a(0) = 1/4.
    # Use that bound near zero to avoid cancellation.
    if not x > one/4:
        a = one/4
    else:
        a = 3*(1-2*(x/2).tanh()/x)/(x*x)
    h = x/x.sinh()
    return h*h.sqrt()*(t-z*t**3*a/2).exp()/(1+t/4).sqrt()


def upper(t):
    """Airy upper bound. Only used from 2 to 14."""
    u = t/arb(8).sqrt()
    d = t*t*(u/u.tanh()+t/2)
    q = t*t.sqrt()*(1+t)
    w = (q*q/2).root(3)
    assert w > 3
    airy = (t+q*q/(4*d)-2338*w/1000).exp()*(1+3*(-1562*w/1000).exp())
    return (2*pi).sqrt()*q*airy/(1+t/4).sqrt()


def certify(n):
    assert -arb.airy_ai_zero(1) > arb("2.338")
    assert -arb.airy_ai_zero(2) > arb("3.9")
    # The n cells on [0,1] have radius 1/(2n), exactly dyadic.
    # For both subtractions x = sqrt(t). Omit a small initial
    # interval (all omitted terms are nonnegative).
    bias_gain = arb(0)
    noise_gain = arb(0)
    tail = arb(0)
    for i in range(n):
        cell = arb(2*i+1, 1)/(2*n)
        if i >= 2:
            t = 2*cell**2
            bias_gain += (4-t*t)*lower(t)
            t = 4*cell**2
            gain = one/4-1/(4+t)-t**3/(720*(1+t/4)**2)
            noise_gain += gain*lower(t)
        t = 2+12*cell
        tail += (t*t-4)*upper(t)/t.sqrt()
    # For L>14, E[L^2 1_{L>14}]/12 <= 3 integral_10^infty t exp(-2t) dt.
    b = one/3-arb(2).sqrt()*bias_gain/(6*pi*n)+tail/(pi*n)+63*(-arb(20)).exp()/4
    q = one/4-4*noise_gain/(pi*n)
    c = 3*(b*q*q/4).root(3)
    print("Cubic cost <=", b.upper())
    print("Noise <=", q.upper())
    print("C <=", c.upper())
    assert b < arb("0.066611")
    assert q < arb("0.220747")
    assert c < arb("0.280")


if __name__ == "__main__":
    certify(2**16)
