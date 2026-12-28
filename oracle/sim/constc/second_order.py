"""Brownian constant §3i and grid correction, after Proposition 11.

Run with python-flint 0.9.0. The shift parameters and polynomial coefficients
are trial inputs. All interpolation, polynomial and expectation bounds use Arb.
"""
from math import comb

from flint import arb

from conditional_shift import grid_norms, shift_nodes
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


def brownian():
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
                               X, J, (7, 27))
    second = charge(nodes, data, p0+j*a*a, alpha+j*(1-k), d, poly)
    print("Section 3i constant cost and lower bound", first, (base-first-second).lower())
    assert base > arb("0.28384618") and first < arb("0.09392880")
    assert second < arb("0.01765371") and base-first-second > arb("0.172263")


def grid_correction():
    b, d, k, e, a, z, ell = map(arb, (
        "0.5429", "0.5522", "0.1955", "0.04921", "0.1898", "0.1073", "2.37"))
    sigma, error, bound = grid_norms(b, d, k, e, a, z, ell)
    c0 = k*b*b+2*e
    # D''(x) = exp(-v) P(v), v=bx. Bound P, P', P'' times exp(-v).
    p = c0+(c0+e)/one.exp()+4*e/arb(2).exp()
    dp = c0+e+2*e/one.exp()
    assert p < arb("0.26") and b*(p+dp) < 1 and b*b*(p+2*dp+2*e) < 2

    def data(x):
        h = (-b*x).exp()
        D = k-(k*(1+b*x)-e*x*x)*h
        return D, D, x*(c0-b*e*x)*h

    limit = data(c0/(b*e))[0]
    X = [
        -156081, -104715, -53349, -164960, -112243, -69241, -33748, -2387, 24886, 50173, 72858,
        93485, 98091, 98016, 97769, 97958, 97591, 96912, 93607, 91837, 87635, 84645, 81459,
        76263, 71067, 21515, 21515, 21200, 21200, 21200, 21200, 21515, 20256, 21231, 20286,
        19028, 19028, 18398, 18398, 17611, 16982, 16982, 15841, 15212, 15212, 14425, 13795
    ]
    J = [
        1289, 2276, 3262, 1712, 2394, 2484, 3886, 3872, 5093, 4276, 4864, 6490, 49710, 101208,
        144933, 184313, 215766, 241990, 262276, 279002, 296026, 302739, 306581, 313495, 320408,
        434093, 429706, 422267, 414027, 405692, 400309, 390536, 381338, 373778, 367448, 360671,
        352716, 345418, 338728, 333075, 327924, 318715, 314124, 308440, 301946, 297384, 291189
    ]
    poly = list(map(arb, (
        "9.999999999628362e-07", "7.757606370895065e-06", "0.3059340165331542",
        "-0.4029792546199942", "0.4039964872843653", "-0.31065539223980654",
        "0.17872336036296455", "-0.07470528899053391", "0.02134018245826346",
        "-0.0036925095269305097", "0.00028918459188986834"
    )))
    first, nodes = shift_nodes(sigma, one, lambda x: data(x)[:2], (limit, limit),
                               (arb("0.30"), arb("0.30")), c0/2, arb("0.004"),
                               X, J, (6, 27))
    cost = first+charge(nodes, data, limit, c0/2, None, poly)
    upper = arb("0.24499")
    beta = (k-(cost+upper/3)/2-(2*upper*error/3).sqrt())/bound
    print("Grid charge, squared error and uniform bound", cost, error, bound)
    print("kinkLim lower bound", beta.lower())
    print("Grid correction lower bound", (arb("1.16518")*beta).lower())
    assert cost < arb("0.15614621") and error < arb("0.00682164")
    assert 0 < bound < arb("1.611251") and beta > arb("0.0268215")
    assert arb("1.16518")*beta > one/32


if __name__ == "__main__":
    brownian()
    grid_correction()
