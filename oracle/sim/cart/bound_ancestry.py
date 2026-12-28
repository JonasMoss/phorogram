"""Rational bounds for the deterministic reduction in cart-ancestry.md.

No sample data or random generator. Quadrature uses rational enclosures. The printed
decimals are for orientation. All decisions below use exact rational numbers.
"""
from decimal import Decimal
from fractions import Fraction as Q
from math import factorial, prod

N = 770 * 1024
h = Q(1, 1024)


def exp_lower(x):
    assert x >= 0
    return sum(x**j / factorial(j) for j in range(100))


def exp_upper(x):
    assert 0 <= x < 51
    return (sum(x**i/factorial(i) for i in range(50))
            + x**50/factorial(50)/(1-x/51))


def mills(z):
    # 1/sqrt(2 pi) < 2/5, since pi > 25/8.
    assert z > 0
    return Q(2, 5) / (z * exp_lower(z*z/2))


def guards():
    z = Q("5.86")
    assert 770 * z*z < Q("162.84")**2
    span = 8 * mills(z)
    slope = 4 * N * mills(Q(9))
    # W' differs from W by less than a millionth. A one-cell bridge
    # crossing an additional 0.999 above both ends suffices here.
    assert h*h < Q("0.000001")
    assert 2 * Q(".999")**2 / h > 2000
    upward = Q(N, 2**2000)
    legs = 2*N*face_bound(12, 12) + 4*N*face_bound(16, 40)
    assert legs < Q(4, 10**10)
    return span, slope, upward, legs


def localization():
    """All mesh, path and initial polygon contests in the window."""
    r, delta = Q("2.8"), Q(1, 64)
    assert delta % h == 0 and 770 % delta == 0
    n = (r-delta)//h
    assert n == 2851 and n*h+delta <= r
    mean = h*(n+1)/2
    second = h*h*(n+1)*(2*n+1)/6
    assert 3*(mean+delta)/4 <= mean
    sqrt3 = Q("1.732")
    assert sqrt3**2 < 3
    assert 2/sqrt3*12*h+Q("1.5e-6") < Q(".014")
    threshold = sqrt3*(2*r*mean-second)-Q(".014")
    # S is the mean left increment. Conditioning it on the endpoint of
    # the reversed Brownian motion removes exactly the left slope variance.
    var_s = h*(n+1)*(2*n+1)/(6*n)
    assert var_s > mean**2/(3*r-delta)
    var = var_s+(mean+delta)**2/(4*(r-delta))+9*delta/4
    z = Q("8.43")
    assert threshold > 0 and threshold**2 > z*z*var
    displacement = 64*(770/delta)*mills(z)
    # For 4*r <= length <= 64. Above 64 the global range guard suffices.
    assert 2*sqrt3*Q(3, 16)*(4*r)**2 > 78+Q("1e-6")
    negative = 4*770/exp_lower(Q(78**2, 2*65))
    assert Q("16.32")*(negative+displacement) < Q("1e-9")

    lengths = [Q(64)]
    for _ in range(19):
        l = lengths[-1]
        lengths.append(min(3*l/4, l/2+r))
    for depth, stop in [(19, Q(1, 8)), (16, 4*Q(".22")/3), (15, 4*Q(".30")/3)]:
        assert lengths[depth] <= stop < lengths[depth-1]
        print("localized branch", depth, "length at most", float(lengths[depth]))
    return negative, displacement


def face_bound(n, cutoff):
    # b_1 = 1, b_2 = sqrt(pi/2) < 1.254, b_{j+2} = b_j/j.
    assert Q(11, 7) < Q("1.254")**2
    b = Q(1) if n % 2 else Q("1.254")
    for j in range(1 if n % 2 else 2, n, 2):
        b /= j
    return b * Q(cutoff, 32)**(n-1) / factorial(n-1)


def obstruction():
    r = 127*h
    start = 1612*r + h/2
    assert 1 < start < 257 and 513 < start + 3*127 < 769
    assert 1024*r == 127 and r < Q(1, 8)
    assert Q(".2") < Q(".0002")*2/h-Q(".17")
    assert Q(".0002")*2/h+Q(".17") < Q(".6")
    assert Q(".17")-64*Q(".00001") > Q(".169")
    floor = Q(".169")**2*(1-1/(16*r)-Q(1, 128))
    assert floor > Q(".0139")
    assert Q("3.464")**2 < 12
    assert (3*Q("3.464")/16+Q(".75"))*(4*r)**2 > Q(".34")
    assert 2*r*Q(".17")+Q(".1")+Q(".0005") < Q(".15")
    assert Q(".55")*(1+Q(".85")) > 1 and Q(".85")**2 < 1-Q(".51")**2
    # Reflection and the cap estimate. Round each summand up separately.
    def tail(b, duration):
        return 50 / exp_lower(2*(Q(".96")*b)**2/duration)

    failure = 2*N*(tail(Q(".1"), h/2)+tail(Q(".01"), h/1000))
    assert failure < Q(".000001")
    price = Q(0)
    for i in range(-64, 65):
        u = (abs(i)+Q(".51"))*h
        assert u < Q(".51")*r
        b = Q("3.464")*(2*r*r-Q("1.55")*u*u)-Q(".17")*(r+(i+1)*h)-Q(".0005")
        assert b > Q(".05")
        price += -((-2*tail(b, h/2)) // Q(1, 10**10)) * Q(1, 10**10)
    assert price < Q(".01")
    bad = Q(".000002")
    diff = Q(".00001") + Q(".01")/4 + 8*bad - (1-bad)*Q(".0139")
    assert diff < Q("-.0113") and Q("1.2")*diff < Q("-.0135")
    assert Q(".17")*h+2*Q(".00001") < Q(".0002")
    assert 2*Q(".0002")*32*Q(".4") < Q(".006")
    print("adverse shapes: mesh floor", float(floor), "node failure bound", float(price))


def hull_bounds():
    assert 1+12*526 == 6313
    assert sum(Q(1, i) for i in range(1, 1025)) < Q("7.51")
    # Upper exponential series via geometric tail from term 50.
    t = Q("1.82")**2/3+Q(".8")*Q("6.01")
    upper = exp_upper(t)
    assert Q("1.8")*Q("1.4")*upper/Q("1.8")**12 < Q(".81")
    overflow = Q(".81")**263
    assert overflow < Q(1, 10**23)
    assert 1024-Q("1.82") > 31*32
    width = Q(2048, 2**96)
    assert width == Q(1, 2**85)
    unresolved = (526*1024+1)*(2*1024*mills(Q(31))+1024**2*width)
    assert unresolved < Q(1, 10**13)
    return overflow, unresolved


def continuous_candidates():
    # The tighter increment guard is charged only in the outer calculation.
    slope = 4*N*mills(Q("8.25"))
    assert slope < Q("2.55e-10")
    gamma, M, eps = Q("1.86"), Q("11.02"), Q("1e-8")
    assert Q("8.25")/(1-h)+Q("1.82")+eps+gamma/2 < M
    assert M+gamma/2+4*h < 12
    assert eps/(gamma-Q("1.82")) == Q("0.00000025") < h/2
    # Cycle bound for tilts [-M,M] and the centered half-block shift.
    assert 1 < (Q(".8")*M)**2/2 < exp_lower(Q("3.661"))
    assert (gamma**2/8+12*h*h/2)/3 < Q(".145")
    assert exp_upper(Q(".2623")) < Q("1.3")
    a = 526*(Q("7.5")*Q(".2623")-Q(".3")*Q("5.661")-Q(".145"))
    count = 1/exp_lower(a)
    assert count < Q("1e-27")
    assert 1052*(1+Q("7.5")) == 8942 and 2*8942 == 17884
    return slope, count


def tolerance_bound():
    # Wedge slack on a face of duration d. The scale is kappa*sqrt(d),
    # kappa = eps - .04*d. Its square peaks at d = eps/(3*.04).
    eps, curvature = Q("1e-8"), Q(".04")
    delta = eps/curvature
    root = Q(".0005")
    scale = Q("2e-12")
    assert root**2 == delta < h
    assert 4*eps**3/(27*curvature) < scale**2
    # The drift derivative has at most one interior jump on a short face.
    variation = Q(".007")
    assert 2*(Q("3.465")-Q("1.86"))*delta+2*Q("3.465")*h < variation
    v = variation*root
    # E exp(2 |integral e dm'|) <= E exp(v chi_3), denominator >= 1-v.
    assert 3*exp_upper(Q("1.6")*v+v*v/2) < 4*(1-v)**2*Q(".87")**2
    miss = scale**2/6 + v*scale/4 + 2*Q(".87")*scale
    assert miss < Q("3.5e-12")
    # Bound the mean number of short faces after the change of law.
    mu = 2*Q(".8")*Q("11.02")*root
    assert mu < Q(49, 1052)
    assert (exp_upper(Q(".145"))-1)*(mu+mu**2) < (Q(49, 1052)-mu)**2
    prob = 49*Q("3.5e-12")
    assert prob < Q("1.72e-10")
    return prob


def barrier_error():
    # Degree 19. Use the larger exponent 12 instead of 23/2.
    k = Q(3, 8)
    assert Q(24, 2*32) == k and exp_upper(5*k*k) < Q("2.1")
    positive = prod(range(1, 22, 2))*Q("2.1")*Q(10, 9)**12
    negative = Q(prod(range(1, 20, 2)), 2)
    remainder = k**20*(positive+negative)/factorial(20)
    assert remainder < Q("1.3e-16")
    debit = Q("16.32")*528*1024*Q("1.3e-16")
    assert debit < Q("1.15e-9")
    return debit


def winner_check(coupled):
    """Check the winner recursion against exhaustive sums on tiny chains.

    Units for this test are W/sqrt(12), so all comparisons use rationals.
    An interior knot can be fixed, and ties have positive mass.
    """
    from collections import defaultdict
    from itertools import product

    step = Q(1, 16)
    end = 9
    marginal = ({Q(0): Q(1)},) + tuple(
        {Q(0): Q(1)} if i == 4 else
        {Q(-1, 16): Q(1, 5), Q(0): Q(1, 2), Q(1, 16): Q(3, 10)}
        for i in range(1, end)) + ({Q(0): Q(1)},)

    def edge(y, z):
        # A positive nonseparable transfer factor for the second test.
        return Q(1)/(1+16*abs(y-z)) if coupled else Q(1)

    def bids(i, j, y, z):
        length = (j-i)*step
        first = i+(j-i+3)//4
        for k in range(first, j-(first-i)+1):
            g = (k-i)*(j-k)*step**2
            center = y+(z-y)*((k-i)*step)/length+g
            yield k, center, g

    def stop(i, j, y, z, unit):
        length = step*(j-i)
        value = 12*(z-y)**2/length
        if length > Q(1, 8):
            value += 4*length**3
        return value if not unit else -(value // -unit)*unit

    def scan(i, j, grid, unit):
        result = stop(i, j, grid[i], grid[j], unit)
        if j-i <= 2:
            return result
        _, k = min((-(grid[k]-center)**2/g, k)
                   for k, center, g in bids(i, j, grid[i], grid[j]))
        return min(result, scan(i, k, grid, unit)+scan(k, j, grid, unit))

    def law(i, j, y, z, measures, unit):
        # Use unnormalized chain weights throughout. A branch with no
        # further split integrates out all its remaining interior ordinates.
        price = stop(i, j, y, z, unit)
        if j-i <= 2:
            if j-i == 1:
                return {price: edge(y, z)}
            return {price: sum(p*edge(y, v)*edge(v, z) for v, p in measures[i+1].items())}
        out = defaultdict(Q)
        offers = list(bids(i, j, y, z))
        for k, center, g in offers:
            for value, weight in measures[k].items():
                score = (value-center)**2/g
                restricted = list(measures)
                for t, pivot, scale in offers:
                    if t == k:
                        continue
                    restricted[t] = {v: w for v, w in measures[t].items()
                                     if ((v-pivot)**2/scale, -t) < (score, -k)}
                    if not restricted[t]:
                        break
                else:
                    left = law(i, k, y, value, restricted, unit)
                    right = law(k, j, value, z, restricted, unit)
                    for a, u in left.items():
                        for b, v in right.items():
                            out[min(price, a+b)] += weight*u*v
        return out

    exact, rounded = defaultdict(Q), defaultdict(Q)
    quantum = Q(1, 128)
    for grid in product(*marginal):
        mass = prod(edge(y, z) for y, z in zip(grid, grid[1:]))
        for mu, y in zip(marginal, grid):
            mass *= mu[y]
        a = scan(0, end, grid, 0)
        b = scan(0, end, grid, quantum)
        assert a <= b <= a+end*quantum
        exact[a] += mass
        rounded[b] += mass
    for reference, unit in [(exact, 0), (rounded, quantum)]:
        assert 0 < sum(reference.values()) <= 1
        if not coupled:
            assert sum(reference.values()) == 1
        assert law(0, end, Q(0), Q(0), marginal, unit) == reference
    assert sum(exact.values()) == sum(rounded.values())
    print("coupled" if coupled else "product", "winner laws agree with exhaustive sums")
    assert Q("1.2")*32/2**22 < Q(".00000916")
    assert exact != rounded
    n, depth = 64*1024, 0
    while n > 128:
        n = 3*n//4
        depth += 1
    assert depth == 22


def cover_law(edges, source, sink, cheap):
    """Finite price law bounding a minimum over paths with disjoint interiors.

    Edges (i,j) have i < j, with numbered vertices in time order. Price laws
    are dictionaries of price -> mass. For cheap=True return a CDF upper
    bound, otherwise a CDF lower bound. All edges must lead to the sink.
    """
    from collections import defaultdict

    laws = {sink: {Q(0): Q(1)}}
    for i in sorted({a for a, _ in edges}, reverse=True):
        jumps = defaultdict(list)
        count = 0
        for (a, j), edge in edges.items():
            if a != i:
                continue
            assert i < j and sum(edge.values()) == 1 and min(edge.values()) >= 0
            for x, u in edge.items():
                for y, v in laws[j].items():
                    jumps[x+y].append((count, u*v))
            count += 1
        cdf = [Q(0)]*count
        last = Q(0)
        laws[i] = {}
        for t, changes in sorted(jumps.items()):
            for k, w in changes:
                cdf[k] += w
            value = min(Q(1), sum(cdf)) if cheap else max(cdf)
            if value > last:
                laws[i][t] = value-last
            last = value
        assert last == 1
    return laws[source]


def cover_check():
    """Paired pruned CART prices on overlapping paths, with shared grid data."""
    from collections import defaultdict
    from functools import cache
    from itertools import product

    step = Q(1, 16)
    edges = [(0, 4), (0, 8), (4, 8), (4, 12), (8, 12)]
    free = [i for i in range(1, 12) if i % 4]

    @cache
    def price(g, stride):
        # Heights in W/sqrt(12), so the squared scores are rational.
        n = len(g)-1
        length = step*n
        a, b = g[0], g[-1]
        root = 12*(b-a)**2/length
        if length <= Q(1, 8):
            return root

        def gain(k):
            z = k*(n-k)*step**2
            return (a+(b-a)*Q(k, n)+z-g[k])**2/z

        k = max((k for k in range(stride, n, stride) if n <= 4*k <= 3*n), key=gain)
        return min(root+4*length**3, price(g[:k+1], stride)+price(g[k:], stride))

    def covering(c):
        return min(c[0, 4]+c[4, 12], c[0, 8]+c[8, 12], c[0, 4]+c[4, 8]+c[8, 12])

    def cdf(law, t):
        return sum((v for k, v in law.items() if k <= t), Q(0))

    def compare(paths):
        weights = Q(1, len(paths))
        joint = defaultdict(Q)
        bounds = []
        for m in range(2):
            laws = {e: defaultdict(Q) for e in edges}
            for pair in paths:
                for e in edges:
                    laws[e][pair[m][e]] += weights
            reverse = {(12-j, 12-i): law for (i, j), law in laws.items()}
            bounds.append([cover_law(g, 0, 12, m == 0) for g in (laws, reverse)])
        for x, y in paths:
            joint[covering(x), covering(y)] += weights
        ticks = sorted({p for pair in joint for p in pair}
                       | {p for both in bounds for law in both for p in law})
        lower = Q(0)
        for t, u in zip(ticks, ticks[1:]):
            cheap = min(cdf(law, t) for law in bounds[0])
            costly = min(1-cdf(law, t) for law in bounds[1])
            assert cheap >= sum(w for (x, y), w in joint.items() if x <= t)
            assert costly >= sum(w for (x, y), w in joint.items() if y > t)
            lower += (u-t)*(Q(".84")*(1-cheap-costly)-Q(".36")*min(cheap, costly))
        exact = sum(min(Q(".84")*(x-y), Q("1.2")*(x-y))*w for (x, y), w in joint.items())
        assert lower <= exact
        return lower, exact

    paths = []
    for heights in product((Q(-1, 128), Q(3, 64)), repeat=len(free)):
        g = [Q(0)]*13
        for i, y in zip(free, heights):
            g[i] = y
        costs = [{(i, j): min(8*(j-i)*step, price(tuple(g[i:j+1]), m))/(12*step)
                  for i, j in edges} for m in (1, 2)]
        paths.append((g, costs))

    def given(indices):
        groups = defaultdict(list)
        for g, costs in paths:
            groups[tuple(g[i] for i in indices)].append(costs)
        assert len(groups) == 2**len(indices)
        detail = [compare(ps) for ps in groups.values()]
        assert all(len(ps)*len(groups) == len(paths) for ps in groups.values())
        return tuple(sum(values)/len(groups) for values in zip(*detail))

    assert len(paths) == 512
    lower, exact = given([])
    coarse, check1 = given([2, 6, 10])
    finer, check2 = given([2, 6, 10, 1, 5, 9])
    assert check1 == check2 == exact and lower < coarse < finer < exact
    result = lower, coarse, finer, exact
    assert result == (Q(-6053, 327680), Q(-2821, 655360), Q(767, 819200), Q(27109, 3276800))
    assert 64*Q(3, 4)**22 <= Q(1, 8) < 64*Q(3, 4)**21
    assert Q("1.2")*64/2**22 < Q(".00001832")
    print("finite covering bounds and exact average", *(str(x) for x in result))


def affine_bounds():
    # Discovery histories first, before imposing any more tests on cells.
    k = (Q("3.465")-Q("1.86"))/32**3
    assert Q("3.465")**2 > 12 and 2*Q(".8")*k+k*k/2 < Q(".000079")
    assert 17884+116 == 18000
    assert exp_upper(Q("1.098")) < 3
    exponent = 117*Q("1.098")-2*526*1024*Q(".000079")
    excess = 1/exp_lower(exponent)
    assert excess < Q("1e-18")
    jumps = 2*528*1024*mills(Q(10))
    assert jumps < Q("9e-18")
    # Uniform relative polynomial approximation on each panel.
    drift = Q(12, 32)
    assert 15*(15-12-drift-Q(".5")) > 24
    assert (12+drift)**2+4*(24+Q("7.5")) < (18-drift)**2
    assert 104+2 <= 2*54-1
    eps = Q("5e-21")
    # Omitted reflection factors are at least 1-exp(-48).
    tau = 1/exp_lower(Q(48))
    series = exp_upper(Q("47.125"))**2 / 4**105
    assert (series+2*tau)/(1-2*tau) < eps
    assert ((1-eps)/(1+eps))**2 > 1-4*eps
    loss = Q("16.32") * 528*1024*4*eps
    assert loss < Q("1.77e-13")
    return Q("16.32")*(excess+jumps)+loss


def gauss_panels(order=54):
    """Enclose the even-order Gauss-Legendre rule on [0,1]."""
    assert order > 0 and order % 2 == 0
    D = 2**128

    def legendre(n):
        # b at the end is order! D^order P_order(n/D), with a for its predecessor.
        a, b = 0, 1
        for j in range(order):
            a, b = b, (2*j+1)*n*b - (j*D)**2*a
        return a, b

    # Isolate the positive roots by exact signs, reflect to get the others.
    count = 0
    for left in range(0, D, D//1024):
        right = left+D//1024
        pos = legendre(left)[1] > 0
        if (legendre(right)[1] > 0) == pos:
            continue
        while right-left > 1:
            mid = (left+right)//2
            if (legendre(mid)[1] > 0) == pos:
                left = mid
            else:
                right = mid
        a, b = legendre(left)
        assert b*legendre(right)[1] < 0
        lo, hi = Q(left, D), Q(right, D)
        # On [-1,1], |P'_(order-1)| <= (order-1)^2 by Markov's polynomial inequality.
        v, dv = abs(Q(a, factorial(order-1)*D**(order-1))), Q((order-1)**2, D)
        assert v > dv
        wlo = (1-hi**2)/(order*(v+dv))**2
        whi = (1-lo**2)/(order*(v-dv))**2
        count += 2
        yield (1+lo)/2, (1+hi)/2, wlo, whi
        yield (1-hi)/2, (1-lo)/2, wlo, whi
    assert count == order


def pi_bounds():
    # Machin's identity, with alternating lower and upper bounds.
    def atan(x, n):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n+1))
    return (16*atan(Q(1, 5), 19)-4*atan(Q(1, 239), 20),
            16*atan(Q(1, 5), 20)-4*atan(Q(1, 239), 19))


def marked_check():
    """Check the shared-anchor mass and the sharp uniform adjacency bound."""
    pilo, pihi = pi_bounds()
    # G(r) = 1+r^2 + sqrt(2*r^2/pi)*correction, up to truncation.
    # Use alternating partial sums before taking a square root.
    def correction(r2, n):
        assert 0 < r2 <= Q(9, 64)
        return sum((-r2/2)**i * (1+(1+r2)/(2*i+1)) / factorial(i)
                   for i in range(n+1))

    def enclose(r2, shared, lower):
        # For equal anchors the probability is 2*(1+r^2)-G(r).
        # For two marks, the adjacency probability in the wedge is 1/G(r).
        a, b = Q(lower), Q(lower)+Q(1, 10**18)
        target = (lambda x: 1+r2-x) if shared else (lambda x: 1/x-(1+r2))
        assert 0 < target(b) < target(a)
        assert target(b)**2*pihi < 2*r2*correction(r2, 19)**2
        assert 2*r2*correction(r2, 20)**2 < target(a)**2*pilo
        print("shared anchor" if shared else "adjacent marks", "in",
              f"({lower}, {Decimal(b.numerator)/b.denominator})")

    r2 = 12**2*h
    enclose(r2, True, "0.528283899375522160")
    enclose(r2, False, "0.570461687561304989")
    enclose(r2/2, False, "0.667380301147889206")


def continuous_check():
    """Two consecutive killed Brownian steps, one free grid ordinate."""
    unit = Q(1, 10**30)

    def down(x):
        return (x//unit)*unit

    def integrand(y, upper):
        # All three factors are increasing on [0,1].
        def e(x, up):
            p = exp_upper(x)
            if up:
                p -= x**50/factorial(50)/(1-x/51)
            return down(1/p)+(unit if up else 0)
        left, right = 1-e(2*y, not upper), 1-e(3*y/2, not upper)
        assert left >= 0 and right >= 0
        return e((1-y)**2, upper)*left*right

    low = high = masslo = masshi = Q(0)
    for l, u, a, b in gauss_panels():
        masslo += down(a)
        masshi += down(b)+unit
        low += down(a)*integrand(l, False)
        high += (down(b)+unit)*integrand(u, True)
    assert masslo <= 1 <= masshi
    eps = Q("5e-21")
    low *= (1-eps)/(1+eps)
    high *= (1+eps)/(1-eps)

    # Independent check by integrating the alternating series for
    # exp(-((1-y)^2 + b*y)) termwise, using the beta integral.
    def integral(b, n):
        return sum((-1)**j * b**k * factorial(2*j-2*k)
                   / (factorial(j-k)*factorial(2*j-k+1))
                   for j in range(n+1) for k in range(j+1))

    def reference(n):
        other = 101-n  # 50 if n=51, and conversely
        return (integral(Q(0), n)+integral(Q("3.5"), n)
                -integral(Q(2), other)-integral(Q("1.5"), other))

    assert 0 < low <= high
    assert low < reference(51) <= reference(50) < high
    pilo, pihi = pi_bounds()
    assert Q(".16193575152768815973")**2*pihi < low**2
    assert high**2 < Q(".16193575152768815974")**2*pilo
    print("two-cell probability strictly between 0.16193575152768815973 and 0.16193575152768815974")


def check():
    continuous_check()
    marked_check()
    winner_check(False)
    winner_check(True)
    cover_check()
    obstruction()
    bounds = guards() + localization() + hull_bounds()
    for name, value in zip(("span", "slope guard", "upward", "leg cap",
                            "negative long winner", "displacement", "hull count",
                            "contact test"), bounds):
        print(name, f"{Decimal(value.numerator) / value.denominator:.8g}")
    # X and M lie in [0,8]. The range of the paired transform has length 16.32.
    debit = Q("16.32") * sum(bounds)
    print("localization debit including hull tests", f"{float(debit):.8g}")
    assert debit < Q(".0000005")
    assert Q(".00947")-Q(".000128") == Q(".009342")
    assert Q("-.0093415") - Q(".0000005") == Q("-.009342")
    # Charge the stronger guard in addition to the original slope bound.
    extra = Q("16.32")*sum(continuous_candidates()) + barrier_error()
    print("outer debit including Taylor truncation", f"{float(debit+extra):.8g}")
    assert debit+extra < Q(".00000033")
    grid_debit = debit + Q("16.32")*sum(continuous_candidates()) + affine_bounds()
    print("outer debit with affine panels", f"{float(grid_debit):.8g}")
    assert grid_debit < Q(".00000033")
    assert Q("-.00934167")-Q(".00000033") == Q("-.009342")
    # Each subgap of length l costs at most (l/h)^10 times the full-cell
    # error above, so every subdivision fits the same Taylor budget.
    joins = Q("16.32")*tolerance_bound()
    series_total = debit+extra+joins
    print("winner allowance, Taylor and affine", f"{float(series_total):.8g}",
          f"{float(grid_debit+joins):.8g}")
    assert series_total < Q("3.28e-7") and grid_debit+joins < Q("3.27e-7")
    # The gradient comparison in the note gives these two variance bounds.
    c2, r, b = Q(64, 3), Q(3, 7), Q(1, 32)
    assert Q(".435")**2 < 4 * Q(".154") * Q(".31")
    for size in (Q(1, 8), r):
        assert (size-b)**2 < (size-r/4)/2

    def internal(scale):
        return 4*c2*Q(8, 3)*scale*(1-b/scale)**3

    coarse = 128/r + 2*c2 + internal(r)
    fixed = internal(Q(1, 2))
    v, w = [4*x*h/(Q("4.6")*256) for x in (coarse, fixed)]
    assert v == Q(19007725, 13674479616) and w == Q(1875, 6029312)
    for variance, allowance, target in [(v, Q(".00672"), Q("-.002622")),
                                        (w, Q(".00318"), Q("-.006162"))]:
        assert allowance > debit
        assert Q(".18")**2 * variance < (allowance-debit)**2
        assert target - allowance == Q("-.009342")
        print("variance", variance, "sufficient threshold", target)


if __name__ == "__main__":
    check()
