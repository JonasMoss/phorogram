"""Arb certificate for the unrefined upper bound in brownian-constant.md §3b.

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
    return (840 + 96*t)/1000


def frequency_sq(t):
    return t*t*(2 + t*ratio(t))


def moment_bounds(x, mesh, extra=False):
    """Upper bounds for the three two-time integrals, before the weights."""
    sinh = (lambda s: (x*s).sinh()/x) if not x.is_zero() else (lambda s: s)
    den = sinh(one)

    def sigma(s):
        return (sinh(s)*sinh(1-s)/den).sqrt()

    def H(s):
        return (sinh(s)**3/(sinh(1-s)*den)).sqrt()

    # The singular H(1) is never needed. The last interval can only
    # appear through its reflection or the diagonal calculation.
    ends = [H(u) for u in mesh[:-1]] + [None]
    rows = []
    for i, (a, b) in enumerate(zip(mesh, mesh[1:])):
        width = b-a
        mid = (a+b)/2
        # Jensen with weights 1 and s for the concave standard deviation.
        m0 = width*sigma(mid)
        m1 = width*mid*sigma((a*a+a*b+b*b)/(3*mid))
        # Integrate the secant of the convex H with the same weights.
        left, right = ends[i:i+2]
        if right is None:
            h0 = h1 = None
        else:
            h0 = width*(left+right)/2
            h1 = width*((2*a+b)*left+(a+2*b)*right)/6
        rows.append((m0, m1, h0, h1))

    # Strictly ordered cells. Prefixes reduce the double sum to one pass.
    R = arb(0)
    A = B = D = M0 = M1 = H0 = H1 = arb(0)
    for i, (m0, m1, h0, h1) in enumerate(rows):
        # Reflection u -> 1-u on the second cell.
        n0, n1, k0, k1 = rows[-1-i]
        if i:
            A += 2*((1-z)*M0*n0 + z*H0*k0)
            B += 2*((1-z)*(M0*n1+M1*n0) + z*(H0*k1+H1*k0))
            D += 2*((1-z)*M1*n1 + z*H1*k1)
            R += 8*((1-z)*M1*m1 + z*H1*(k0-k1))
        # Same cell. Bound by Cauchy-Schwarz and drop the ordering.
        A += m0*n0
        B += m0*n1+m1*n0
        D += m1*n1
        R += 4*m1*m1
        if i+1 < len(rows):
            M0 += m0
            M1 += m1
            H0 += h0
            H1 += h1
    if extra:
        return 3*A, 3*B, 3*D, 3*R
    return 3*A, 3*B, 3*D


def moments(groups, m):
    """Use chords in x^2 between consecutive moment bounds."""
    half = [arb(j*j)/(2*m*m) for j in range(m+1)]
    mesh = half + [1-s for s in reversed(half[:-1])]
    for j in range(groups+1):
        t = 4*(arb(j)/groups)**2
        right = frequency_sq(t)
        vals = moment_bounds(right.sqrt(), mesh)
        if j:
            slope = tuple((b-a)/(right-left) for a, b in zip(prev, vals))
            yield left, prev, slope
        left, prev = right, vals


def lower(t, end, coeff):
    """Lower bound for f(t) on a cell with right endpoint end."""
    left, vals, slope = coeff
    dx = frequency_sq(t) - left
    A, B, D = (a + b*dx for a, b in zip(vals, slope))
    moment = (4*A + t*(2*B + t*D))/(4+t)
    # x/sinh x and the trace decrease in t, so use the right endpoint.
    x = frequency_sq(end).sqrt()
    base = x/x.sinh()
    ev = 3*(x/x.tanh()-1)/(2*x*x)
    return base*base.sqrt()*(t+t**3*(ratio(t)*ev-moment)/2).exp()/(1+t/4).sqrt()


def upper(t):
    """Airy upper bound on the interval from the cutoff through 14."""
    u = t/arb(8).sqrt()
    d = t*t*(u/u.tanh()+t/2)
    q = t*t.sqrt()*(1+t)
    w = (q*q/2).root(3)
    assert w > 3
    airy = (t+q*q/(4*d)-2338*w/1000).exp()*(1+3*(-1562*w/1000).exp())
    return (2*pi).sqrt()*q*airy/(1+t/4).sqrt()


def certify(n, groups=512, m=96):
    assert -arb.airy_ai_zero(1) > arb("2.338")
    assert -arb.airy_ai_zero(2) > arb("3.9")
    assert n % groups == n % 32 == 0
    # Both subtractions use t=4s^2, so the bias cutoff is a cell boundary.
    cut = 4*(arb(29)/32)**2
    bias_gain = noise_gain = tail = arb(0)
    for j, coeff in enumerate(moments(groups, m)):
        for i in range(max(2, j*n//groups), (j+1)*n//groups):
            cell = arb(2*i+1, 1)/(2*n)
            t = 4*cell**2
            f = lower(t, 4*(arb(i+1)/n)**2, coeff)
            if i < 29*n//32:
                bias_gain += (cut*cut-t*t)*f
            gain = one/4-1/(4+t)-t**3/(720*(1+t/4)**2)
            noise_gain += gain*f
    k = n//8
    for i in range(k):
        cell = arb(2*i+1, 1)/(2*k)
        t = cut+(14-cut)*cell
        tail += (t*t-cut*cut)*upper(t)/t.sqrt()
    b = cut**2/12-bias_gain/(3*pi*n)+(14-cut)*tail/(12*pi*k)+63*(-arb(20)).exp()/4
    q = one/4-4*noise_gain/(pi*n)
    c = 3*(b*q*q/4).root(3)
    print("Cubic cost <=", b.upper())
    print("Noise <=", q.upper())
    print("C <=", c.upper())
    assert b < arb("0.062483")
    assert q < arb("0.219699")
    assert c < arb("0.273048")
    return b.upper(), q.upper()


if __name__ == "__main__":
    certify(2**19)
