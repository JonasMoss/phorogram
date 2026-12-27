"""Outward-rounded proof of the upper bound in brownian-constant.md section 3b.

Requires python-flint (tested with 0.9.0). Each subinterval is enclosed
by an Arb ball including its endpoints or bounded using monotonicity.
"""
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

ctx.prec = 100
pi = arb.pi()
one = arb(1)
z = 1 - 8/(3*pi)


def ratio(t):
    return (840+96*t)/1000


def frequency(t):
    return t*(2+t*ratio(t)).sqrt()


def trace(x):
    return (x/x.tanh()-1)/(2*x*x)


def check_tilt(n, m):
    """Enclose the mean and covariance terms on n intervals of lengths."""
    # Symmetric mesh refined at the two ends of the bridge.
    knots = [arb(j*j)/(2*m*m) for j in range(m+1)]
    mid = [(2*arb(j)+1)/(2*m) for j in range(m)]
    for i in range(n):
        a, b = 4*arb(i)/n, 4*arb(i+1)/n
        x = frequency(a)
        if i == 0:
            primitive = [s*s/2-s**3/3 for s in knots]
            h = one/18
            r = one/6
        else:
            coth = 1/x.tanh()
            c = 1/(2*x*x.sinh())
            primitive = [(s*coth-c*((2*s-1)*x).sinh())/(2*x) for s in knots]
            h = (coth+1/x-2*sum(s/(x*s).tanh() for s in mid)/m)/(2*x)
            r = trace(x)
        mean_sq = (2*sum(((knots[j+1]-knots[j])*(primitive[j+1]-primitive[j])).sqrt()
                         for j in range(m)))**2
        lhs = (1-z)*(mean_sq+b*r/(pi*pi))+z*(1+b/4)*h
        assert lhs < ratio(a)*trace(frequency(b)), (a, b, lhs)


def lower(t):
    """Lower bound for the tilt, with t the excursion duration."""
    x = frequency(t)
    h = x/x.sinh()
    return h*h.sqrt()*t.exp()/(1+t/4).sqrt()


def upper(t):
    """Airy upper bound. Only used from 5/2 to 14."""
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
    check_tilt(8192, 16)
    # The n cells on [0,1] have radius 1/(2n), exactly dyadic.
    # Both subtractions use a square substitution. Omit a small initial
    # interval (all omitted terms are nonnegative).
    cut = arb(5)/2
    bias_gain = arb(0)
    noise_gain = arb(0)
    tail = arb(0)
    for i in range(n):
        cell = arb(2*i+1, 1)/(2*n)
        if i >= 2:
            t = cut*cell**2
            bias_gain += (cut*cut-t*t)*lower(t)
            t = 4*cell**2
            gain = one/4-1/(4+t)-t**3/(720*(1+t/4)**2)
            noise_gain += gain*lower(t)
        t = cut+(14-cut)*cell
        tail += (t*t-cut*cut)*upper(t)/t.sqrt()
    # For L>14, E[L^2 1_{L>14}]/12 <= 3 integral_10^infty t exp(-2t) dt.
    b = cut**2/12-cut.sqrt()*bias_gain/(6*pi*n)+(14-cut)*tail/(12*pi*n)+63*(-arb(20)).exp()/4
    q = one/4-4*noise_gain/(pi*n)
    c = 3*(b*q*q/4).root(3)
    print("Cubic cost <=", b.upper())
    print("Noise <=", q.upper())
    print("C <=", c.upper())
    assert b < arb("0.063637")
    assert q < arb("0.219908")
    assert c < arb("0.274892")


if __name__ == "__main__":
    certify(2**18)
