"""Brownian constant §3i and grid correction, after Proposition 11.

Run with python-flint 0.9.0. The shift parameters and polynomial coefficients
are trial inputs. All interpolation, polynomial and expectation bounds use Arb.
"""
from math import comb, factorial

from flint import arb, arb_poly

from bound import AVERAGED, GAMMA, GRID, HEIGHT, UPPER
from conditional_shift import differentiate, polynomial_grid_norms, shift_nodes
from curvature import expectation, kernel, one


def charge(nodes, data, limit, alpha, joint, poly):
    """Majorize the sum of D(x) and x G'(x) terms, where x=q S."""
    n = 1024
    size = 4*n
    left, right = [arb(0)]*size, [arb(0)]*size
    M = arb("0.26")  # bound on |D''|, with |D'''| <= 1 and |D''''| <= 2
    for weight, q, cost in nodes:
        assert weight > 0 and q > 0 and cost >= 0
        h = q/n
        err = M*h*h/8
        previous = integral = arb(0)
        a0 = alpha
        for i in range(size):
            x = h*(i+1)
            _, D, derivative = data(x)
            left[i] += weight*(previous+err)
            right[i] += weight*(D+err)
            previous = D
            if cost.is_zero():
                continue

            # a=(D/x)', A=x a. Piecewise interpolation errors for a and A.
            a1 = (derivative-D/x)/x
            y = h*i
            if joint is not None and not (x <= joint or y >= joint):
                ea = arb("1.1")*h/2
                eA = arb("0.45")*h/2
            elif joint is not None and y >= joint:
                ea = 14*h*h/8
                eA = arb("2.1")*h*h/8
            else:
                ea = h*h/16
                eA = h*h/6

            # Integrate the upper chord of a², then majorize its primitive
            # by its own chord plus h |b1-b0|/8 on this cell.
            b0, b1 = (abs(a0)+ea)**2, (abs(a1)+ea)**2
            extra = h*abs(b1-b0)/8
            left[i] += cost*(y*(integral+extra)+(y*abs(a0)+eA)**2)
            integral += h*(b0+b1)/2
            right[i] += cost*(x*(integral+extra)+(x*abs(a1)+eA)**2)
            a0 = a1

    degree = len(poly)-1

    def translate(x):
        return [sum(poly[j]*comb(j, i)*x**(j-i) for j in range(i, degree+1))
                for i in range(degree+1)]

    # Bound the necessary upward shift by the Bernstein coefficients.
    lift = arb(0)
    for i in range(size):
        coefs = translate(one*i/n)
        coefs[0] -= left[i]
        coefs[1] -= n*(right[i]-left[i])
        scaled = [v/comb(degree, j)/n**j for j, v in enumerate(coefs)]
        for j in range(degree+1):
            value = sum(comb(j, k)*scaled[k] for k in range(j+1))
            lift = max(lift, (-value).upper())

    # S >= 4. Use D <= limit and x G'(x) <= M² x²/2.
    tail = translate(arb(4))
    tail[0] -= limit*sum(w for w, _, _ in nodes)
    square = M*M*sum(cost*q*q for _, q, cost in nodes)/2
    for j, v in enumerate([16, 8, 1]):
        tail[j] -= square*v
    assert all(v > 0 for v in tail), tail
    result = expectation(poly, endpoint=True)+lift
    print("Polynomial lift and expected cost", lift, result, flush=True)
    return result


def brownian(height=HEIGHT):
    m, d, b, z, a, k, j = map(arb, (
        "0.173", "0.5856", "0.6834", "0.3106", "1.01", "0.4999", "0.008243"))
    alpha = m*(b-z)/(2*d)
    p0 = m+alpha*d**2
    sigma, eta, base, _ = kernel(m, d, b, z, a, k, j)
    for n, cap in enumerate([arb("0.26"), 1, 2], 2):
        outer = m*b**(n-1)*(abs(b-n*z)+z/one.exp())
        main = max(2*alpha, outer) if n == 2 else outer
        correction = j*a**(2-n)*(2+k+2**n*(1+2*k)+3**n*k)
        assert main+correction < cap
        if n == 2:
            assert main < arb("0.12")
    assert p0 < arb("0.192") and 2*arb("0.30")/d < arb("1.1")
    assert 1/d+12*arb("0.30")/d**2 < 14

    def data(s):
        if s <= d:
            L, slope = alpha*s*s, 2*alpha*s
        else:
            assert s > d
            u = s-d
            h = m*(-b*u).exp()
            L, slope = p0-h*(1+z*u), h*(b-z+b*z*u)
        v = (-s/a).exp()
        D = L+j*a*a*(1-v)**2*(1-k*v)
        return L, D, slope+j*a*v*(1-v)*(2+k-3*k*v)

    X = [
        -175389, -134318, -113612, -92906, -132632, -88142, -51305, -20085, 7565, 33160, 55399,
        76333, 95359, 106867, 108694, 105229, 104082, 100777, 96332, 93607, 89523, 83505, 78225,
        73509, 68793, 19028, 19028, 18398, 19028, 18398, 17611, 17611, 16982, 15841, 15841,
        15212, 15212, 14425, 13795, 13795, 12851, 12082, 11453, 10666, 10036, 10036, 8895
    ]
    J = [
        5930, 25320, 63862, 102404, 3169, 2953, 3336, 4821, 6078, 5284, 7599, 8740, 11656,
        35566, 77616, 125601, 154243, 184819, 211726, 226254, 245285, 255582, 269008, 272797,
        276587, 398693, 394808, 391190, 385559, 380914, 375050, 369541, 363788, 358088, 351094,
        344477, 337446, 333254, 327580, 322890, 317963, 311243, 307243, 303637, 296406, 292772,
        288887
    ]
    poly = list(map(arb, (
        "3.579405377066372e-05", "-0.002779305867704085", "0.21535706302195212",
        "-0.886613515857583", "5.148165370530222", "-16.575970957289826", "31.49211129223869",
        "-38.6180263467684", "32.10684239490675", "-18.499990212937725", "7.400052743072173",
        "-2.0166907654109685", "0.3570642562476823", "-0.037008133017721385",
        "0.0017028717485986933"
    )))
    first, nodes = shift_nodes(sigma, eta, lambda x: data(x)[:2], (p0, p0+j*a*a),
                               (arb("0.12"), arb("0.30")), alpha, arb("0.003"),
                               X, J, (7, 27), height=height)
    second = charge(nodes, data, p0+j*a*a, alpha+j*(1-k), d, poly)
    print("Section 3i constant cost and lower bound", first, (base-first-second).lower())
    assert base > arb("0.28384618") and first < arb("0.09392880")
    assert second < arb("0.01765371") and base-first-second > arb("0.172263")


def averaged_norms(H, b):
    """Clip the second convolution and average it over [-t,t]."""
    t, ell = arb("1.64"), arb("1.67686651")
    K = [arb(0)]+list(map(arb, (
        "0.162360578578391", "1.08074259601486", "-5.2220287084712",
        "15.9641751626064", "-28.6224660365762", "33.3746820783835",
        "-26.7520323761365", "15.3043957891136", "-6.4187912292221",
        "2.00960949952611", "-0.474083897281865", "0.0841399366800116",
        "-0.0110003734589469", "0.000983778847619203", "-4.20483255302821e-05",
        "-3.27870489486992e-06", "8.58688288748222e-07", "-9.64160986174289e-08",
        "7.43790470819414e-09", "-4.333044418839e-10", "1.97119481696608e-11",
        "-7.09232203397631e-13", "2.02264989082264e-14", "-4.54787746750328e-16",
        "7.960806453124e-18", "-1.06148044914643e-19", "1.04054467482211e-21",
        "-7.06242951288703e-24", "2.96186501613295e-26", "-5.7767376105374e-29"
    )))

    def outer(P, Q, u):
        # Positive half-line, excluding the common exponential exp(-b*u).
        shifted = arb_poly(Q)(arb_poly([u, 1]))
        poly = arb_poly(P)*shifted
        return sum(x*factorial(i)/(2*b)**(i+1) for i, x in enumerate(poly.coeffs()))

    def inner(P, Q, u):
        return sum(x*y*u**(i+j+1)*factorial(i)*factorial(j)/factorial(i+j+1)
                   for i, x in enumerate(P) for j, y in enumerate(Q))

    V = 2*outer(H, H, 0)
    A2 = 2*outer(K, K, 0)
    cross = (-b*t).exp()*(outer(H, K, t)-outer(K, H, t)+inner(H, K, t))
    rho = (-2*b*t).exp()*(2*outer(K, K, 2*t)-inner(K, K, 2*t))/A2
    assert 0 < rho < 1

    prob = (ell/arb(2).sqrt()).erf()
    f = (2/arb.pi()).sqrt()*(-ell**2/2).exp()
    second = prob-ell*f+ell**2*(1-prob)
    # Probabilists' Hermite polynomials evaluated at the clipping threshold.
    hermite = [arb(1), ell]
    for i in range(1, 19):
        hermite.append(ell*hermite[-1]-i*hermite[-2])
    covariance = prob**2*rho + sum(
        (f*hermite[n-2])**2*rho**n/factorial(n) for n in range(3, 22, 2))
    error = V-2*prob*cross/t+A2*(second-covariance)/(2*t*t)
    return error, A2.sqrt()*ell


def grid_correction(height=HEIGHT, upper=UPPER):
    b, ell, k = map(arb, ("0.85", "2.35684178", GRID.k))
    H = [k, k*b]+list(map(arb, (
        "0.005850093458", "-0.05304583771", "0.03135338653", "-0.01058154989",
        "0.001674981621", "-0.0001412371857", "4.344566984e-06"
    )))
    K = [0]+list(map(arb, (
        "0.19047560313", "0.16083585742", "0.047745091157", "-0.0083222554229",
        "0.0076234247447", "-0.0016455567432", "0.00023097661557", "-1.6592391992e-05",
        "6.2039765133e-07", "-1.5248617574e-08"
    )))
    sigma, error, bound = polynomial_grid_norms(b, b, H, K, ell)

    # Majorize both signs by a multiple of exp(bx) on the positive half-line.
    exp_lower = arb_poly([b**j/factorial(j) for j in range(24)])
    multiplier = arb_poly([1, arb("0.3")])**16

    def certify(P, lower, upper, skip=0):
        for diff, start in [(P-lower*exp_lower, 0), (upper*exp_lower-P, skip)]:
            assert all(v > 0 for v in (multiplier*diff).coeffs()[start:])

    # In k*exp_lower-H the constant and linear terms vanish by construction.
    certify(arb_poly(H), arb("-0.06"), k, 2)
    Hp = differentiate(H, b)
    P = Hp
    for cap in [arb("0.26"), 1, 2]:
        P = differentiate(P, b)
        certify(arb_poly(P), -cap, cap)
    alpha = -Hp[1]/2
    value, derivative = arb_poly(H), arb_poly(Hp)

    def data(x):
        h = (-b*x).exp()
        D = k-h*value(x)
        return D, D, -h*derivative(x)

    limit = k+arb("0.06")
    X = [
        -156081, -104715, -53349, -165452, -112243, -69241, -33748, -2387, 24886, 50173, 72858,
        93485, 102562, 103812, 103623, 101431, 101406, 99636, 96912, 94237, 88815, 86534, 79405,
        74375, 69344, 21200, 21200, 21200, 21515, 21515, 20965, 19972, 19028, 19028, 18398,
        17611, 17611, 16982, 15841, 15212, 14425, 14425, 13795, 12537, 12082, 11453, 10666
    ]
    J = [
        1262, 2264, 3267, 2386, 2444, 2564, 4145, 4090, 5406, 4575, 5099, 6984, 39959, 91769,
        137860, 180287, 209542, 235490, 256983, 272283, 287120, 293013, 301134, 303394, 305653,
        428689, 419284, 411534, 406246, 396279, 388455, 380515, 373614, 366830, 360153, 353311,
        345549, 339681, 334594, 328805, 323524, 315774, 310808, 306279, 299620, 295108, 290581
    ]
    poly = list(map(arb, (
        "9.999999999519942e-07", "9.262099924327999e-05", "0.22521039641856247",
        "0.21831878995317644", "-1.5526992777944821", "3.3156135773866726",
        "-4.251523755838184", "3.651736342858964", "-2.159114653030727", "0.8691034697173321",
        "-0.22558664633506043", "0.032044692904767746", "-0.0007246681557295932",
        "-0.000439846975656847", "4.502561761335149e-05"
    )))
    first, nodes = shift_nodes(sigma, one, lambda x: data(x)[:2], (limit, limit),
                               (arb("0.30"), arb("0.30")), alpha, arb("0.004"),
                               X, J, (6, 27), height=height)
    cost = first+charge(nodes, data, limit, alpha, None, poly)
    upper = arb(upper)
    beta = (k-(cost+upper/3)/2-(2*upper*error/3).sqrt())/bound
    print("Grid charge, squared error and uniform bound", cost, error, bound)
    print("kinkLim lower bound", beta.lower())
    correction = 2*arb(GAMMA)*beta
    print("Grid correction lower bound", correction.lower())
    assert cost < arb(GRID.cost) and 0 < error < arb(GRID.error)
    assert 0 < bound < arb(GRID.norm) and beta > arb(GRID.beta)
    assert correction > arb(GRID.correction)
    # Averaging changes only the bounded test. Reuse the certified charge.
    assert AVERAGED.k == GRID.k and AVERAGED.cost == GRID.cost
    error, bound = averaged_norms(H, b)
    assert 0 < error < arb(AVERAGED.error) and 0 < bound < arb(AVERAGED.norm)
    beta = (k-(arb(AVERAGED.cost)+upper/3)/2-(2*upper*error/3).sqrt())/bound
    print("Averaged test squared error and uniform bound", error, bound)
    print("Averaged grid correction lower bound", (2*arb(GAMMA)*beta).lower())
    assert beta > arb(AVERAGED.beta)
    assert 2*arb(GAMMA)*arb(AVERAGED.beta) > arb(AVERAGED.correction)
    return AVERAGED


if __name__ == "__main__":
    brownian()
    grid_correction()
