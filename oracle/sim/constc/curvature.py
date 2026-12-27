"""Brownian constant, section 3g. Run with python-flint 0.9.0.

Arb verifies a polynomial majorant of the integrated charge and evaluates
its expectation by the Airy transform. Only the choice of tangents uses
floating point. All assertions must run.
"""
from math import comb, exp, factorial, prod

from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

ctx.prec = 150
one = arb(1)
density = (2/arb.pi()).sqrt()
root2 = arb(2).sqrt()


def expectation(poly, *, endpoint=False):
    """Moments of UV (3g) or one endpoint sampled with chord weights (3h)."""
    rho = 1/arb(2).root(3)
    if endpoint:
        weights = [(i+2, 2*(-1)**i*factorial(i)*k) for i, k in enumerate(poly)]
    else:
        weights = [(2*i+2, (2*i+2)*factorial(i)**2*k) for i, k in enumerate(poly)]

    def terms(z):
        d, dp, _, _ = (rho*z).airy()
        if d.contains(0):
            return [], d
        # Taylor coefficients of m = d'/d from m' = z/2 - m^2.
        a = [rho*dp/d]
        for j in range(weights[-1][0]):
            x = z/2 if j == 0 else (one/2 if j == 1 else 0)
            a.append((x-sum(a[i]*a[j-i] for i in range(j+1)))/(j+1))
        return [w*a[i] for i, w in weights], d

    def integrand(t, analytic):
        values, d = terms(t*1j)
        if not values:
            return acb("nan")
        return sum(values)/d**2

    # Each unsigned moment has a positive measure. Apply the triangle
    # inequality before summing, and iterate the bound on |d(it)|^2 six times.
    values, d = terms(acb(0))
    factor = prod(prod(range(6*i+3, 6*i+7)) for i in range(6))
    tail = sum(abs(v) for v in values)*factor/(35*32**35*d.real**2)
    main = acb.integral(integrand, 0, 32, abs_tol=1e-16, rel_tol=1e-16)
    assert main.is_finite() and 0 < tail < arb("1e-10")
    return (main.real+arb(0, tail))*(2/rho)**2/(2*arb.pi())


def ceiling(mean):
    """Upper bound on the guarantee from the mean-only formula of section 3f."""
    heights = [56, 117, 168, 216, 265, 318, 380, 455, 555, 700, 912, 1022,
               1133, 1245, 1357, 1469, 1579, 1688, 1796, 1949]
    atoms = []
    first = cost = arb(0)
    left, pl, el = arb(0), arb(0), one
    for i, height in enumerate(heights):
        s = arb(height)/1000
        right = 4*one*(i+1)/19
        if i < 19:
            pr, er = (right/root2).erf(), (-right**2/2).exp()
        else:
            pr, er = one, arb(0)  # last interval is [4,infinity)
        first += s.sqrt()*density*(el-er)
        cost += s*s*(pr-pl)/2
        atoms.append((s, pr-pl+density*(left*el-right*er)))
        left, pl, el = right, pr, er
    q = arb("2.115")
    f2 = g2 = arb(0)
    for s, w in atoms:
        for t, v in atoms:
            for dist in (s+t, abs(s-t)):
                x = dist/q
                kernel = w*v*(-x).exp()/(8*q)
                f2 += (1+x)*kernel
                g2 += q*q*(1-x)*kernel
    assert g2.sqrt() < 4*mean.root(4)**3*first
    assert cost+f2 < arb("0.166084")
    print("Section 3f method ceiling", (cost+f2).upper())


m, d, b, z, a, k, h, j = map(arb, (
    "0.163", "0.7106", "0.6953", "0.334", "1.0774", "0.4999", "2.0604", "0.007439"))
alpha = m*(b-z)/(2*d)
p0 = m+alpha*d**2
charge = arb("0.173")*h*h


def remainder(tau2, a, k):
    """Expected excess of q^2 (p'')^2 over its allowance proportional to uw."""
    def tail(v):
        return density*v*(-v*v/2).exp()+(1-v*v)*(v/root2).erfc()

    def g(x):
        return (1-(-x).exp())**4

    x0, cap = arb("1.256"), arb("0.16592")
    assert x0.exp() < 1+2*x0 and (4*x0/(1+2*x0)**2)**2 < cap
    assert (x0+1)*(x0.exp()-1) > 3*x0
    total = g(x0)*tail((charge/cap).sqrt())
    for i in range(500):
        x = x0+arb(i)/200
        deriv = 4*(-x).exp()*(1-(-x).exp())**3
        weight = (g(x+one/200) if i < 499 else 1)-g(x)
        assert weight > 0
        total += weight*tail((charge*2*x/deriv).sqrt())
    return k*k*a**4*tau2*total


def kernel(m, d, b, z, a, k, j):
    """Squared norms of H, H', H'' and the cost of the p'' tail."""
    alpha = m*(b-z)/(2*d)
    p0 = m+alpha*d**2

    def moment(s, power, finite):
        # Integral of x^power exp(-s x) up to d or infinity.
        if s.is_zero():
            assert finite
            return d**(power+1)/(power+1)
        assert s > 0
        end = (-s*d).exp() if finite else arb(0)
        value = (1-end)/s
        for i in range(1, power+1):
            value = (i*value-d**i*end)/s
        return value

    norms = [arb(0) for _ in range(3)]
    for finite in (True, False):
        # Expand in polynomials times exponentials starting at 0 or d.
        offset = arb(0) if finite else d
        pieces = [(arb(0), [p0, arb(0), -alpha])] if finite else [(b, [m, m*z])]
        for i, v in [(1, 2+k), (2, -1-2*k), (3, k)]:
            pieces.append((i/a, [j*v*a*a*(-offset*i/a).exp()]))
        for order in range(3):
            for s, P in pieces:
                for t, Q in pieces:
                    norms[order] += 2*sum(v*w*moment(s+t, i+l, finite)
                                          for i, v in enumerate(P) for l, w in enumerate(Q))
            pieces = [(s, [(i+1)*(P+[0])[i+1]-s*v for i, v in enumerate(P)])
                      for s, P in pieces]
    var, sig2, tau2 = norms
    assert b > 2*z and 0 < k < one/2 and 0 < j < k*sig2
    eta = 1-2*charge*k*k*a*a*tau2
    extra = remainder(tau2, a, k)
    base = 2*(p0+j*a*a)-var-extra
    print("Squared norms", norms)
    print("eta, tail cost and corrected base", eta, extra, base)
    return sig2.sqrt(), eta, base, extra


def interpolation(n, stop=8):
    """Integrated weights for linear interpolation against |N(0,1)|."""
    weights = [arb(0) for _ in range(n+1)]
    left, pl, el = arb(0), arb(0), one
    for i in range(1, n+1):
        right = stop*one*i/n
        pr, er = (right/root2).erf(), (-right**2/2).exp()
        mass, first = pr-pl, density*(el-er)
        weights[i-1] += (right*mass-first)/(right-left)
        weights[i] += (first-left*mass)/(right-left)
        left, pl, el = right, pr, er
    return weights, 1-pl+stop*density*el  # second moment above stop


def majorize(poly, sigma, eta):
    """Prove E_r G(r,Y) <= poly(Y) on the entire positive half-line."""
    n = 1024
    weights, tail = interpolation(n)
    assert 0 < 4*sigma < eta
    mf, df, bf, zf, af, ef = map(float, (m, d, b, z, alpha, eta))

    def affine(target):
        # For r >= 8 take the constant upper bound p0 on L.
        intercept, slope = 2*p0*tail, 6*sigma*tail
        scale = 8*float(sigma)*float(target)**0.75
        for i in range(1, n+1):
            # Locate a useful tangent in floating point.
            r = 8*i/n
            lo, hi = 0., 32.
            for _ in range(36):
                v = (lo+hi)/2
                x = v-df
                deriv = af if x <= 0 else mf*(bf-zf+bf*zf*x)*exp(-bf*x)/(2*v)
                if scale*r/(2*v**1.5)+4*r*r*deriv > ef:
                    lo = v
                else:
                    hi = v
            # Verify the tangent and the resulting line globally using balls.
            v, r = arb(v), 8*one*i/n
            if v <= d:
                J, B = alpha, arb(0)
            else:
                assert v > d
                t = v-d
                e = m*(-b*t).exp()
                J = e*(b-z+b*z*t)/(2*v)
                B = p0-e*(1+z*t)-J*v*v
            c = (eta-4*r*r*J)/(4*sigma*r)
            assert c > 0
            intercept += weights[i]*2*r*r*B
            slope += weights[i]*6*sigma*r/c.root(3)
        return intercept, slope

    degree = len(poly)-1

    def difference(left, target):
        # Power coefficients in (Y-left) of the polynomial minus a line.
        intercept, slope = affine(target)
        coefs = [sum(poly[j]*comb(j, i)*left**(j-i) for j in range(i, degree+1))
                 for i in range(degree+1)]
        coefs[0] -= intercept+left*slope
        coefs[1] -= slope
        return coefs

    def check(left, right):
        mid = (left+right)/2
        coefs = difference(left, mid)
        scaled = [v*(right-left)**i/comb(degree, i) for i, v in enumerate(coefs)]
        if all(sum(comb(i, l)*scaled[l] for l in range(i+1)) > 0
               for i in range(degree+1)):
            return 1
        assert right-left > arb("0.000001"), (left, right)
        return check(left, mid)+check(mid, right)

    print("Intervals verified by Bernstein coefficients", check(arb(0), arb(4)))
    assert all(v > 0 for v in difference(arb(4), arb(4)))


def certify():
    mean = expectation([0, 1])
    assert arb("0.1757064275") < mean < arb("0.1757064276")
    ceiling(mean)
    sigma, eta, base, extra = kernel(m, d, b, z, a, k, j)
    assert eta > arb("0.99474") and extra < arb("0.000108")
    assert base > arb("0.27103606")
    poly = list(map(arb, (
        "0.002275", "0.61503754506", "-0.27703452750", "0.77137239555",
        "-1.48506348531", "1.78111191151", "-1.30045369129",
        "0.55773554224", "-0.12827694030", "0.01215030653")))
    majorize(poly, sigma, eta)
    cost = expectation(poly)
    assert cost < arb("0.10259294")
    print("Expected polynomial", cost)
    print("Section 3g lower bound", (base-cost).lower())
    assert base-cost > arb("0.16844")


if __name__ == "__main__":
    certify()
