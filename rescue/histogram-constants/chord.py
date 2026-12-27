"""Arb certificate for the parabolic lower bound on C in section 3c."""
from math import comb
from flint import acb, acb_poly, arb, ctx

ctx.prec = 96
one = arb(1)
c = 1/arb(2).root(3)
a = one/2
h = (4*a/3)**3
X = acb_poly([0, 1])


def coeffs(z, r):
    """P, Q such that d_z^j f = P[j] f + Q[j] f_x."""
    P = [acb_poly([1]), acb_poly([0])]
    Q = [acb_poly([0]), acb_poly([one/2])]
    D = [acb(1), r/2]
    for j in range(3):
        for seq in (P, Q):
            seq.append((X+z/2)*seq[j]+(j*one/2)*seq[max(0, j-1)])
        D.append((z*D[j]+j*D[max(0, j-1)])/2)
    for j in range(1, 5):
        for k in range(1, j+1):
            for seq in (P, Q):
                seq[j] -= seq[j-k]*(comb(j,k)*D[k])
    return P, Q


def transform(z):
    d, dp, _, _ = (c*z).airy()
    e, ep, _, _ = (c*(z+2*a)).airy()
    f, g, r = e/d, 2*c*ep/d, 2*c*dp/d
    P, Q = coeffs(z, r)
    d0 = g*g-(4*a+2*z)*f*f
    U = [d0/4]
    V = [-f*f/2]
    W = []
    for j in range(4):
        b = -a**j*f*g-j*V[max(j-1, 0)]
        U.append((a**(j+1)*d0+(j+1)*(b-4*z*U[j]))/(8*j+12))
        W.append(b-4*U[j+1]-2*z*U[j])
        V.append(-(a**(j+1)*f*f+(j+1)*U[j])/2)

    def prod(i, j):
        total = acb(0)
        for poly, A in ((P[i]*P[i+1], U), (Q[i]*Q[i+1], W),
                        (P[i]*Q[i+1]+P[i+1]*Q[i], V)):
            total += sum(poly[k]*A[j+k] for k in range(len(poly)))
        return total

    return -2*(sum(comb(3,i)*prod(i,3-i) for i in range(4))-h*prod(0,0)), d


def integrand(t, analytic):
    m, d = transform(t*1j)
    return m/(d*d)


if __name__ == "__main__":
    print(transform(acb(0)))
    t0 = 32
    main = acb.integral(integrand, 0, t0, rel_tol=1e-9, abs_tol=1e-9)
    print(main)
    print(h+2*(2**(8*one/3))/(2*arb.pi())*main.real)

