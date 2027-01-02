"""Interval certificates for Brownian constant §3h and grid correction Prop. 11.

Run with python-flint 0.9.0. Both calculations use the Airy transform of a
single contact distance sampled with the chord weights.
"""
from math import comb, factorial

from flint import arb

from bound import GAMMA, HEIGHT, UPPER
from curvature import density, expectation, interpolation, kernel, one, root2


def shift_nodes(sigma, eta, loss, limits, derivatives, initial, floor, X, J, window=None,
                *, height=HEIGHT):
    """Return the constant cost and the coefficients of D(q S) and q S G'(q S).

    If supplied, window gives the start and end of the second-order rule
    in eighths of a standard deviation. Use the finer mesh in that case.
    """
    bound_L, _ = limits
    second_L, second_D = derivatives
    height = arb(height)
    assert 0 < 4*sigma < eta and 2*bound_L+2*sigma*height < 1
    stride, ns = (16, 512) if window else (8, 128)
    if window:
        window = tuple(v*stride for v in window)
    n = 48*stride
    weights, tail = interpolation(n, 6)
    assert tail > 0 and all(w > 0 for w in weights)
    samples = [(s, *loss(s)) for s in (one*i/ns for i in range(8*ns+1))]
    constant = tail
    shifted = []
    for i in range(1, n+1):
        r = one*i/(8*stride)
        mu = arb(0)
        if i < 4*stride:
            t, lam, slope = arb(0), arb(0), initial*r
        else:
            l, u = divmod(i-4*stride, stride)

            # Extra table endpoints allow a jump when the shift rule changes.
            if window:
                l += sum(i >= boundary for boundary in window)

            def interp(table, scale):
                value = (stride-u)*table[l]+u*table[min(l+1, len(table)-1)]
                return one*value/(stride*scale)

            x, slope = interp(X, 10**5), interp(J, 10**7)
            phi = density*(-x*x/2).exp()/2
            prob = (x/root2).erfc()/2
            mills = (1-prob)/phi
            if window and window[0] <= i < window[1]:
                # Section 3i, using the second derivative.
                lam = t = x+mills/(1+x*mills)
                mu = mills**2/(1+x*mills)-1
                assert mu > 0
            else:
                lam = mills
                t = phi+x*(1-prob)+lam*prob
            slope = max(slope, floor*(r-t))
        assert 0 <= slope < arb('0.06') and 0 <= t
        if not window:
            assert t <= r
        curv = (eta-4*r*slope)/(4*sigma*r)
        assert curv > 0 and max(arb(0), r-t)*bound_L-64*slope <= 0
        # Max of r*L-t*D-slope*s², using interpolation up to 8.
        intercept = max((r*L-t*D-slope*s*s).upper() for s, L, D in samples)
        intercept += (r*second_L+t*second_D+2*slope)/(8*ns**2)
        q = curv.root(3)
        constant += weights[i]*2*r*(sigma*height/q+intercept)
        if i >= 4*stride:
            factor = weights[i]*2*r
            shifted.append((factor*lam, 1/(q*q), factor*mu*2/(3*sigma*curv)))
    return constant, shifted


def charge(sigma, eta, loss, limits, derivatives, initial, floor, X, J, poly, *, height=HEIGHT):
    constant, nodes = shift_nodes(sigma, eta, loss, limits, derivatives, initial, floor, X, J,
                                  height=height)
    shifted = [(w, q) for w, q, _ in nodes]
    multiplier = sum(w for w, _ in shifted)
    bound_D, second_D = limits[1], derivatives[1]

    # Interpolate the weighted shifted sum in S. Bound by the polynomial
    # using all Bernstein coefficients on each cell.
    n, degree = 256, len(poly)-1
    error = second_D*sum(w*q*q for w, q in shifted)/(8*n*n)

    def value(x):
        return sum(w*loss(q*x)[1] for w, q in shifted)

    def translated(x):
        return [sum(poly[j]*comb(j, i)*x**(j-i) for j in range(i, degree+1))
                for i in range(degree+1)]

    left = value(arb(0))
    for k0 in range(4*n):
        right = value(one*(k0+1)/n)
        coefficients = translated(one*k0/n)
        coefficients[0] -= left+error
        coefficients[1] -= n*(right-left)
        scaled = [v/comb(degree, i)/n**i for i, v in enumerate(coefficients)]
        assert all(sum(comb(i, l)*scaled[l] for l in range(i+1)) > 0
                   for i in range(degree+1)), k0
        left = right
    coefficients = translated(arb(4))
    coefficients[0] -= multiplier*bound_D
    assert all(v > 0 for v in coefficients)
    return constant, expectation(poly, endpoint=True)


def brownian(height=HEIGHT):
    m, d, b, z, a, k, j = map(arb, (
        "0.1667", "0.6807", "0.6713", "0.2837", "1.017", "0.4999", "0.007923"))
    alpha = m*(b-z)/(2*d)
    p0 = m+alpha*d**2
    sigma, eta, base, extra = kernel(m, d, b, z, a, k, j)
    assert eta > arb("0.99") and extra < arb("0.00015")
    assert 2*alpha < arb("0.1") and m*b*(b-z) < arb("0.1")
    assert j*(6+18*k) < arb("0.12") and p0 < arb("0.19")
    X = [
        -183985, -146728, -127876, -111951, -97475, -84979, -72278, -59413, -46566,
        -33723, -22206, -10618, -153, 6182, 10976, 14657, 17504, 19707,
        21399, 22498, 22578, 22581, 22516, 22391, 22212, 21985, 21715,
        21408, 21068, 20700, 20306, 19891, 19457, 19007, 18544, 18068,
        17583, 17090, 16590, 16085, 15576, 15063, 14547, 14030, 13512
    ]
    J = [
        11853, 34905, 72312, 110996, 149697, 189686, 227819, 264014, 298501,
        331199, 365076, 397276, 415119, 415487, 416177, 416432, 415904, 414473,
        412139, 409504, 408261, 405954, 402790, 398938, 394542, 389721, 384576,
        379189, 373629, 367953, 362207, 356430, 350654, 344903, 339199, 333558,
        327993, 322515, 317130, 311845, 306665, 301592, 296628, 291774, 287030
    ]
    poly = list(map(arb, (
        "0.00001678570083", "-0.00097504360451", "0.10329637566291",
        "-0.23978289821707", "1.18506368687007", "-3.19191177275857",
        "4.89306722457818", "-4.69960666465618", "2.94159969656989",
        "-1.20095805025163", "0.30842985954073", "-0.04521664862194",
        "0.00288369744082"
    )))

    def loss(s):
        """P(0)-P(s), H(0)-H(s) on nonnegative arguments."""
        if s <= d:
            L = alpha*s**2
        else:
            assert s > d
            L = p0-m*(1+z*(s-d))*(-b*(s-d)).exp()
        x = (-s/a).exp()
        return L, L+j*a*a*(1-x)**2*(1-k*x)

    cost, poly_cost = charge(sigma, eta, loss, (p0, p0+j*a*a),
                             (arb("0.1"), arb("0.22")), alpha, arb("0.003"), X, J, poly,
                             height=height)
    print("Constant and polynomial costs", cost, poly_cost)
    print("Section 3h lower bound", (base-cost-poly_cost).lower())
    assert base > arb("0.27844314") and cost < arb("0.09716620")
    assert poly_cost < arb("0.01103189") and base-cost-poly_cost > arb("0.170245")


def grid_norms(b, d, k, e, a, z, ell):
    return polynomial_grid_norms(b, d, [k, k*b, -e], [0, a, z], ell)


def differentiate(P, rate):
    """Polynomial part of the derivative of P(x) exp(-rate*x)."""
    return [(i+1)*v-rate*u for i, (u, v) in enumerate(zip(P, P[1:]+[0]))]


def polynomial_grid_norms(b, d, H, K, ell):
    def pair(rate, P, other, Q):
        # Twice the integral over the positive half-line.
        return 2*sum(x*y*factorial(i+j)/(rate+other)**(i+j+1)
                     for i, x in enumerate(P) for j, y in enumerate(Q))

    Hp, Kp = differentiate(H, b), differentiate(K, d)
    sigma = pair(b, Hp, b, Hp).sqrt()

    # First two moments of the derivative of the bounded function.
    h = (-ell*ell/2).exp()
    prob = (ell/root2).erf()
    integral = (ell/root2).erfi()/density
    first = prob-density*ell*h
    second = prob-2*density*ell*h+density*h*h*integral
    error = pair(b, H, b, H)-2*first*pair(b, H, d, Kp)+second*pair(d, Kp, d, Kp)
    bound = (ell-h*integral)*pair(d, K, d, K).sqrt()
    return sigma, error, bound


def grid_correction(height=HEIGHT, upper=UPPER):
    """Use a bounded function of filtered white noise to test the slope jumps."""
    b, d, k, e, a, z, ell = map(arb, (
        "0.53026", "0.53931", "0.19515", "0.04731", "0.18975", "0.10482", "2.39635"))

    sigma, error, bound = grid_norms(b, d, k, e, a, z, ell)
    end = (k*b*b+2*e)/(b*e)

    def loss(v):
        D = k-(k*(1+b*v)-e*v*v)*(-b*v).exp()
        return D, D

    limit = loss(end)[0]
    c0 = k*b*b+2*e
    second = arb("0.26")
    assert c0+(c0+e)/one.exp()+4*e/arb(2).exp() < second
    X = [
        -155133, -103478, -77665, -68368, -59779, -51719, -44081, -36806, -29873,
        -23286, -17070, -11262, -5902, -1030, 3331, 7166, 10482, 13300,
        15650, 17576, 19121, 20333, 21253, 21924, 22386, 22677, 22814,
        22824, 22728, 22543, 22286, 21970, 21616, 21251, 20849, 20418,
        19962, 19488, 19000, 18501, 17994, 17483, 16968, 16453, 15938
    ]
    J = [
        0, 0, 28064, 83007, 135230, 184311, 229879, 271604, 309202,
        342456, 371231, 395489, 415309, 430877, 442485, 450503, 455353, 457478,
        457315, 455271, 451714, 446969, 441308, 434961, 428106, 420886, 413446,
        405880, 398265, 390658, 383106, 375643, 368270, 360973, 353838, 346874,
        340084, 333472, 327036, 320777, 314692, 308777, 303030, 297446, 292021
    ]
    poly = list(map(arb, (
        "0.00000500189484862", "-0.00000008629868335", "0.17154180378467773",
        "-0.13563440622380454", "0.06588318910818086", "-0.02480949364350722",
        "0.00793830051353628", "-0.00229564152138132", "0.00062722879074944",
        "-0.00015869317845037", "0.00003289061338214", "-0.00000456175233164",
        "0.00000029932718474"
    )))

    linear, polynomial = charge(sigma, one, loss, (limit, limit),
                                 (second, second), c0/2, arb("0.004"), X, J, poly, height=height)
    cost = linear+polynomial
    upper = arb(upper)
    beta = (k-(cost+upper/3)/2-(2*upper*error/3).sqrt())/bound
    print("Grid charge, squared error and uniform bound", cost, error, bound)
    print("kinkLim lower bound", beta.lower())
    correction = 2*arb(GAMMA)*beta
    print("Grid correction lower bound", correction.lower())

    assert cost < arb("0.15595590") and error < arb("0.00638748")
    assert 0 < bound < arb("1.699901") and beta > arb("0.025907")
    assert correction > arb("0.03018")


if __name__ == "__main__":
    brownian()
    grid_correction()
