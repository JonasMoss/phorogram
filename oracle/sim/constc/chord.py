"""Interval proof of the lower bound in brownian-constant.md, sections 3c and 3f.

Tested with python-flint 0.9.0. Arb encloses the integral through
frequency 32. The Airy equation bounds the rest.
"""
from math import comb, prod

from flint import acb, acb_poly, arb, ctx

from bound import CHORD_K, HEIGHT

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

ctx.prec = 100
one = arb(1)
c = 1/arb(2).root(3)
h = one/3
a = arb(9).root(3)/4  # h = (4a/3)^3
X = acb_poly([0, 1])


def coeffs(z, r):
    """P, Q such that d_z^j f = P[j] f + Q[j] f_x."""
    # First differentiate the numerator and denominator separately.
    P = [acb_poly([1]), acb_poly([0])]
    Q = [acb_poly([0]), acb_poly([one/2])]
    D = [acb(1), r/2]
    for j in range(3):
        for seq in (P, Q):
            term = (X+z/2)*seq[j]
            if j:
                term += (j*one/2)*seq[j-1]
            seq.append(term)
        D.append((z*D[j]+(j*D[j-1] if j else 0))/2)
    # Recover the derivatives of the quotient by the product rule.
    for j in range(1, 5):
        for k in range(1, j+1):
            for seq in (P, Q):
                seq[j] -= seq[j-k]*(comb(j, k)*D[k])
    return P, Q


def transform(z, charge):
    """M_3(z) - charge M_0(z), and the Airy denominator."""
    d, dp, _, _ = (c*z).airy()
    if d.contains(0):
        return acb("nan"), d
    e, ep, _, _ = (c*(z+2*a)).airy()
    f, g, r = e/d, 2*c*ep/d, 2*c*dp/d
    P, Q = coeffs(z, r)

    # Integrals over [a, infinity) of x^j times f^2, f f_x and f_x^2.
    d0 = g*g-(4*a+2*z)*f*f
    U = [d0/4]
    V = [-f*f/2]
    W = []
    for j in range(4):
        b = -a**j*f*g-(j*V[j-1] if j else 0)
        U.append((a**(j+1)*d0+(j+1)*(b-4*z*U[j]))/(8*j+12))
        W.append(b-4*U[j+1]-2*z*U[j])
        V.append(-(a**(j+1)*f*f+(j+1)*U[j])/2)

    def pair(i, j):
        """Integral of x^j times consecutive z derivatives of f."""
        total = acb(0)
        for poly, A in ((P[i]*P[i+1], U), (Q[i]*Q[i+1], W),
                        (P[i]*Q[i+1]+P[i+1]*Q[i], V)):
            total += sum(poly[k]*A[j+k] for k in range(len(poly)))
        return total

    return -2*(sum(comb(3, i)*pair(i, 3-i) for i in range(4))-charge*pair(0, 0)), d


def integrand(t, analytic):
    # The integrand is meromorphic, with zeros of d guarded above.
    m, d = transform(t*1j, h)
    return m/(d*d)


def certify():
    radius = 32
    main = acb.integral(integrand, 0, radius, rel_tol=1e-11, abs_tol=1e-11)
    assert main.is_finite()
    assert arb("0.65453640") < main.real < arb("0.65453642")
    # |M_3(it) - h M_0(it)| <= M_3(0) + h M_0(0).
    mass, d = transform(acb(0), -h)
    factor = prod(range(3, 7))*prod(range(9, 13))
    tail = mass.real*factor/(11*radius**11*d.real**2)
    assert 0 < tail < arb("1e-10")
    K = h+2*(2/c)**2/(2*arb.pi())*(main.real+tail)
    assert 0 < K < arb(CHORD_K.numerator)/CHORD_K.denominator
    C = (27/(8192*K)).root(3)
    assert C > arb("0.125781")
    print("Integral on [0, 32]", main.real)
    print("Absolute tail at most", tail.upper())
    print("Chord remainder at most", K.upper())
    print("Section 3c: C at least", C.lower())
    return CHORD_K


def height_transform(t, analytic):
    """The integrand in (11) for the mean crossing height F at curvature one."""
    z = t*1j
    d, dp, _, _ = (c*z).airy()
    if d.contains(0):
        return acb("nan")
    m = c*dp/d
    u = m*m-z/2
    du = -2*m*u-one/2
    return (u+2*z*du)/(6*d*d)


def mean_height():
    main = acb.integral(height_transform, 0, 32, rel_tol=1e-14, abs_tol=1e-14)
    factor = prod(range(3, 7))*prod(range(9, 13))
    tail = height_transform(acb(0), False).real*factor/(11*32**11)
    assert main.is_finite() and 0 < tail < arb("1e-10")
    result = (2/c)**2/(2*arb.pi()) * (main.real+tail)
    assert 0 < result < arb(HEIGHT), "mean crossing height exceeds the shift input"
    print("Mean crossing height at most", result.upper())
    return result.upper()


def conditional():
    """Section 3f: convex interpolation in r, upper tangents in squared length."""
    from math import exp

    b, k = arb(794)/1000, arb(469)/1000
    height = mean_height()
    D = 4*(height/3).root(4)**3 * k*(b**3/2).sqrt()
    assert 0 < D < 1 and k*b < arb("0.38")

    def upper(r):
        if r == 0:
            return arb(0)
        # Floats only choose the tangency point. Arb verifies the bound there.
        lo, hi = 0.0, 16.0
        for _ in range(50):
            v = (lo+hi)/2
            if float(D*r)/(2*v**1.5) + float(k*b**3*r*r)*exp(-float(b)*v) > 1:
                lo = v
            else:
                hi = v
        v = arb(v)
        assert 0 < v <= 16
        e = (-b*v).exp()
        val = D*r*v.sqrt() + k*b*r*r*(1-(1+b*v)*e) - v*v/2
        slope = D*r/(4*v*v.sqrt()) + (k*b**3*r*r*e-1)/2
        return (val + 256*abs(slope)).upper()

    # For r<=10 the derivative in y is negative at y=256.
    assert D*10/(4*16*4) + (k*b**3*100*(-16*b).exp()-1)/2 < 0
    n = 2048
    left, gl, pl, el = arb(0), arb(0), arb(0), arb(1)
    density = (2/arb.pi()).sqrt()
    total = arb(0)
    for j in range(1, n+1):
        right = one*(10*j)/n
        gr = upper(right)
        pr = (right/arb(2).sqrt()).erf()
        er = (-right**2/2).exp()
        mass = pr-pl
        first = density*(el-er)
        total += gl*mass + (gr-gl)*(first-left*mass)/(right-left)
        left, gl, pl, el = right, gr, pr, er
    total += 1-pl + 10*density*el  # second moment on the upper tail
    lower = b*(k-5*k*k/8) - total
    print("Expected charge at most", total.upper())
    print("Conditional lower bound on C", lower.lower())
    assert lower > arb("0.16386")
    return HEIGHT


if __name__ == "__main__":
    certify()
    conditional()
