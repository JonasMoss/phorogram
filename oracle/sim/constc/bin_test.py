"""Brownian constant §§3j–3k. Run with python-flint 0.9.0, assertions enabled."""
from math import factorial

from flint import acb, arb, fmpz_mpoly_ctx

from bound import HEIGHT, LOWER
from conditional_shift import shift_nodes
from curvature import density, one, root2
from second_order import charge


def chord():
    """Prove the two-distance inequality by polynomial positivity."""
    x, y = fmpz_mpoly_ctx.get(("x", "y")).gens()

    def denominator(t):
        return 24+6*t**2+t**4

    def numerator(t):
        return 24+4*t**2

    def series(t):
        return sum((720//factorial(i+1))*t**i for i in range(6))

    # Q >= 2xy V/W, using the first six nonconstant terms of exp.
    V = series(x)*series(y)
    W = x*y*V+(x*series(x)+1440)*(y*series(y)+1440)
    lhs = 4*V*(W+2*x*y*V)*(x+y)*denominator(x)*denominator(y)
    rhs = W**2*(x*numerator(x)*denominator(y)+y*numerator(y)*denominator(x))
    P = lhs-rhs
    n, m = map(int, P.degrees())

    # Substitute t -> a+t/(1+t) on finite pieces and 4+t on the last.
    def powers(t, a, degree):
        top, bottom = (a+(a+1)*t, 1+t) if a < 4 else (4+t, 1)
        return [top**i*bottom**(degree-i) for i in range(degree+1)]

    for a in range(5):
        X = powers(x, a, n)
        for b in range(a+1):
            Y = powers(y, b, m)
            check = sum(v*X[i]*Y[j] for (i, j), v in P.terms())
            assert min(check.coeffs()) >= 0

    # |(x² numerator(x)/denominator(x))''| <= 8.
    A, B = x**2*numerator(x), denominator(x)
    diff = A.derivative(0)*B-A*B.derivative(0)
    second = diff.derivative(0)*B-2*diff*B.derivative(0)
    for sign in (-1, 1):
        assert min((8*B**3+sign*second).coeffs()) >= 0


def remainder(allowance):
    """Expected excess of Z² (1-sech x)² over allowance*x²."""
    def tail(v):
        return density*v*(-v*v/2).exp()+(1-v*v)*(v/root2).erfc()

    def g(x):
        return (1-1/x.cosh())**2

    x0, cap = arb("1.50553"), arb("0.14690")
    assert x0.sinh()-(x0/2).tanh() < x0
    z = 1/x0.cosh()
    assert z < one/2 and z*z*(1-z*z) < cap and 3*z*z+z < 1
    total = g(x0)*tail((allowance/cap).sqrt())
    for i in range(1000):
        x = x0+one*i/256
        z = 1/x.cosh()
        derivative = 2*(1-z)*z*x.tanh()
        increment = (g(x+one/256) if i < 999 else 1)-g(x)
        assert increment > 0
        total += increment*tail((2*allowance*x/derivative).sqrt())
    return total


def cone_square(u, v, w, uv, uw, vw):
    """E[Z² 1{U,V,Z>0}] from the variances and covariances, by a normal tilt."""
    def term(i, j, ij, iz, jz):
        scale = (i*j).sqrt()
        r = ij/scale
        assert -1 < r < 1
        dr = iz*jz/scale-r*(iz*iz/i+jz*jz/j)/2
        return w*r.asin()+2*dr/(1-r*r).sqrt()

    angles = term(u, v, uv, uw, vw)+term(u, w, uw, uw, w)+term(v, w, vw, vw, w)
    return w/8+angles/(4*arb.pi())


def reward(lag, D, S, X, cross):
    """Maximum in (24), given the variances of D, S, X and covariance of D and X."""
    def moment(t):
        # U = D_variable-S_variable, V = S_variable, Z = X_variable-t*U.
        return cone_square(D+S, S, X-2*t*cross+t*t*(D+S), -S, cross-t*(D+S), t*S)

    # Integrated square of the interval averages, using opposite signs at lag.
    width = 8*lag**2/arb.pi()**2
    return 4*(moment(0)-moment(width/2))/width


def lag_ceiling(covariances, sig2, tau2, V, limit, mass, first):
    """Cap the expected additional reward for every positive separation."""
    cap = arb("0.000142")
    # Cauchy-Schwarz below 1/64 and unconstrained square completion above 256.
    assert tau2.sqrt()/128*(one/8+V.sqrt()/64) < cap
    assert arb.pi()**2/8*((1-2*mass)**2/256+4*first/256**2) < cap

    def check(left, right, low, high):
        error = (right-left)**2/8
        # Interpolate each covariance with a bound on its second derivative.
        d, x, z = (max(a.upper(), b.upper()) for a, b in zip(low, high))
        d += error*tau2/2
        x += error*(4*limit+2*V)
        z += error*(arb("0.26")+sig2)
        if 0 < d < sig2 and z < 0 and d*x > z*z:
            if reward(left, d, sig2-d, x, z) < cap:
                return 1
        assert right-left > one/65536
        mid = (left+right)/2
        center = covariances(mid)
        return check(left, mid, low, center)+check(mid, right, center, high)

    left, right = one/64, arb(256)
    cells = check(left, right, covariances(left), covariances(right))
    print("Uniform pair reward cap and cells", cap, cells, flush=True)


def pair_gain(m, d, b, z, g, f, a, limit, k, eta, sig2, tau2, V):
    """Two-time constraint in §3k. Evaluate the four nonzero covariance entries."""
    mass = limit*d-d**3*(a/3+g*d/4+f*d**2/5)+m*(1+z/b)/b

    def data(t, inner):
        # -H'(t) and the integral of H from 0 to t, for t >= 0.
        if inner:
            return t*(2*a+t*(3*g+4*f*t)), limit*t-t**3*(a/3+g*t/4+f*t**2/5)
        s = t-d
        e = m*(-b*s).exp()
        return e*(b-z+b*z*s), mass-e*(1+z*s+z/b)/b

    def covariances(lag):
        def kernels(x, sign, inner, other):
            first, left = data(sign*x, inner)
            second, right = data(lag-x, other)
            return ((sign*first+second)/2, (sign*first-second)/2,
                    sign*left+right-int(sign > 0))

        # On x=-d-t, t>=0, each kernel is affine times exp(-bt).
        A = kernels(-d, -1, False, False)
        B = [y*b.exp()-x for x, y in zip(A, kernels(-d-1, -1, False, False))]

        # Split at 0, d and lag-d when they fall inside [-d,lag/2].
        if lag > 2*d:
            pieces = [(-d, 0, -1, True, False), (0, d, 1, True, False),
                      (d, lag/2, 1, False, False)]
        elif lag > d:
            assert lag < 2*d
            pieces = [(-d, 0, -1, True, False), (0, lag-d, 1, True, False),
                      (lag-d, lag/2, 1, True, True)]
        else:
            assert 0 < lag < d
            pieces = [(-d, lag-d, -1, True, False), (lag-d, 0, -1, True, True),
                      (0, lag/2, 1, True, True)]

        def covariance(i, j):
            total = (A[i]*A[j]+(A[i]*B[j]+B[i]*A[j])/(2*b)+B[i]*B[j]/(2*b*b))/b
            for lo, hi, sign, inner, other in pieces:
                def integrand(x, analytic):
                    values = kernels(x, sign, inner, other)
                    return 2*values[i]*values[j]

                total += acb.integral(integrand, lo, hi, abs_tol=1e-20, rel_tol=1e-20).real
            return total

        D, S, X = (covariance(i, i) for i in range(3))
        cross = covariance(0, 2)
        assert (D+S-sig2).contains(0) and D*X > cross**2 and S > 0

        return D, X, cross

    first = limit*d**2/2-a*d**4/4-g*d**5/5-f*d**6/6
    first += m*(d/b+(1+d*z)/b**2+2*z/b**3)
    lag_ceiling(covariances, sig2, tau2, V, limit, mass, first)
    lag = arb("3.5")
    D, X, cross = covariances(lag)
    gain = reward(lag, D, sig2-D, X, cross)
    cut = (eta/sig2).sqrt()
    penalty = sig2/k**2*(density*cut*(-cut*cut/2).exp()+(cut/root2).erfc())
    print("Pair gain and tail penalty", gain, penalty, flush=True)
    assert gain > arb("0.0001416802") and 0 < penalty < arb("1e-12")
    return gain-penalty


def brownian(height=HEIGHT):
    chord()
    m, d, b, z, g, f, k, allowance = map(arb, (
        "0.17774", "0.6531", "0.7329", "0.35365", "-0.00752", "-0.01032", "1.627", "0.45"))
    a = (m*(b-z)-3*g*d**2-4*f*d**3)/(2*d)
    limit = m+d**2*(a+d*(g+d*f))

    def norm(P, Q):
        # Polynomial on [0,d], exponential times a polynomial in x-d thereafter.
        inner = sum(v*w*d**(i+j+1)/(i+j+1) for i, v in enumerate(P) for j, w in enumerate(P))
        outer = sum(v*w*factorial(i+j)/(2*b)**(i+j+1)
                    for i, v in enumerate(Q) for j, w in enumerate(Q))
        return 2*(inner+outer)

    V = norm([limit, 0, -a, -g, -f], [m, m*z])
    sig2 = norm([0, 2*a, 3*g, 4*f], [m*(b-z), m*b*z])
    tau2 = norm([2*a, 6*g, 12*f], [m*b*(b-2*z), m*b*b*z])
    eta = 1-2*allowance*tau2/k**2
    extra = tau2*remainder(allowance)/k**4
    base = 2*limit-V-extra
    print("Squared norms", V, sig2, tau2)
    print("eta, tail cost and corrected base", eta, extra, base, flush=True)

    # D >= sig2 R, first by R <= s²/4 and then by R <= 1/k².
    assert g < 0 and f < 0 and 0 < z < b
    assert a+d*(g+d*f) > sig2/4 and limit-m > sig2/k**2
    assert limit < arb("0.2048")
    inner = [2*a+6*abs(g)*d+12*abs(f)*d**2, 6*abs(g)+24*abs(f)*d, 24*abs(f)]
    for n, cap in enumerate([arb("0.26"), 1, 2], 2):
        outer = m*b**(n-1)*(abs(b-n*z)+z/one.exp())
        assert inner[n-2] < cap and outer < cap
    assert arb("0.26")+2*sig2 < arb("0.30")
    assert 2*arb("0.26")/d < arb("1.1") and 1/d+12*arb("0.26")/d**2 < 14

    def data(s):
        if s <= d:
            D = s*s*(a+s*(g+s*f))
            slope = s*(2*a+s*(3*g+4*f*s))
        else:
            assert s > d
            t = s-d
            h = m*(-b*t).exp()
            D, slope = limit-h*(1+z*t), h*(b-z+b*z*t)
        v = (k*s)**2
        R = s*s*(6+v)/(24+6*v+v*v)
        return D-sig2*R, D, slope

    gain = pair_gain(m, d, b, z, g, f, a, limit, k, eta, sig2, tau2, V)
    X = [
        -174611, -121176, -67742, -192615, -137443, -93344, -56189, -24233, 3676, 28698, 51569,
        72490, 91384, 104244, 105606, 103604, 100934, 99007, 95024, 90421, 86062, 82088, 76263,
        70854, 65445, 18398, 18398, 18398, 17611, 17611, 17611, 16982, 17100, 15841, 15212,
        15212, 14425, 13795, 13795, 12537, 12082, 11453, 11453, 10666, 10036, 10036, 8895
    ]
    J = [
        3275, 4431, 5587, 5228, 5945, 7112, 7665, 8189, 9254, 10359, 11215, 12666, 16102, 32573,
        75987, 120948, 154276, 185625, 209633, 235484, 249898, 263040, 276634, 284595, 292556,
        405887, 402446, 396907, 391092, 384092, 379042, 374590, 368693, 363410, 357346, 350563,
        344138, 337794, 332251, 328394, 323569, 316494, 310400, 306296, 301320, 295938, 292190
    ]
    poly = list(map(arb, (
        "7.3316252444020034e-06", "-0.000570466714056514", "0.186566998379734",
        "-0.25882251406967605", "1.2753557502445716", "-4.670045494176563", "9.498073918337283",
        "-12.016975894314584", "10.121005570958381", "-5.852681513437329", "2.338082985625759",
        "-0.6347971349318579", "0.11184943758677575", "-0.011533141201229148",
        "0.0005280538274656857"
    )))
    first, nodes = shift_nodes(sig2.sqrt(), eta, lambda x: data(x)[:2], (limit, limit),
                               (arb("0.30"), arb("0.26")), a-sig2/4, arb("0.0032"),
                               X, J, (6, 27), height=height)
    print("Constant cost", first, flush=True)
    second = charge(nodes, data, limit, a, d, poly)
    print("Section 3j lower bound", (base-first-second).lower())
    assert eta > arb("0.99444") and extra < arb("0.00016166")
    assert base > arb("0.28706558") and first < arb("0.09612055")
    assert second < arb("0.01837734") and base-first-second > arb("0.17256770")
    print("Section 3k lower bound", (base-first-second+gain).lower())
    assert base-first-second+gain > arb(LOWER), "two-time estimate misses the lower bound"
    return LOWER


if __name__ == "__main__":
    brownian()
