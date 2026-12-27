
# A convex sum of hinges paying for the trace shortfall.
ramps = [(Q(".20"), Q("1.602")), (Q(".32"), Q("1.36")), (Q(".09"), Q(".85"))]


def trace_lower(length):
    # Integrate 2(1-cos z)/z^2 against the filter, stopping at degree 62.
    z = rho*pi*length
    z2 = z*z
    total = I(0)
    for j in range(31, -1, -1):
        moment = I(".97")/(2*j+1)-I(".64")/(2*j+5)
        total = moment-z2*total/((2*j+3)*(2*j+4))
    return rho*length*total


def check_ramps(T):
    # Up to g=.24 the minimum is at the largest knot.
    w, a = ramps[0]
    assert Q(".24")*a/2 <= w and I(a*a/4).lo >= c.hi
    # For g in each panel, take an affine minorant of the ramp sum
    # from the subset of hinges active on each linear piece.
    pieces = [(Q(0), Q(0))]
    for w, a in ramps:
        h, p = pieces[-1]
        pieces.append((h+w*a, p+w))
    for j in range(240, 3000):
        u, v = Q(j, 1000), Q(j+1, 1000)
        best = min(u*a*a/4+h-p*a for (w, a), (h, p) in zip(ramps, pieces))
        for (h, p), (_, a), (_, b) in zip(pieces[1:], ramps, ramps[1:]+[(0, 0)]):
            if b <= 2*p/u <= a:
                best = min(best, h-p*p/u)
        diff = 2*(trace_lower(1+u)-T)
        assert diff.lo > 0 and (diff/v+best).lo > k.hi, j
    # For g >= 3 use V(y) >= h-p*y and monotonicity of T.
    h, p = pieces[-1]
    assert I(h).lo > k.hi and (2*(trace_lower(4)-T)).lo > I(p*p).hi


def ramp_charge(t, sd):
    total = I(0)
    for w, a in ramps:
        z = Q(((t-a)/sd).lo*1000//S, 1000)
        e, f = gauss_tail(z)
        total += sd*w*(e-I(z)*f)/(2*half_normal)
    return total

