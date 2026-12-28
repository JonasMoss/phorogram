"""Deterministic prices for fresh CART nodes and selected children.

See oracle/notes/cart-ancestry.md, "A selected parent with continuous children".
NumPy is used only for bounded integer arithmetic. Every comparison in the
certificate is rational. Run without -O. The decimal output is for orientation.
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt

import numpy as np

from bound_ancestry import exp_lower, gauss_panels, pi_bounds

if not __debug__:
    raise RuntimeError("the certificate requires Python assertions")

D = 1 << 24                      # heights in units of sqrt(h)
E = 1 << 29                      # kernel factors
W = 1 << 31                      # quadrature weights
RES = 1 << 22                    # exponential arguments
ORDER = 36
PI_LO, PI_HI = pi_bounds()


def root(x, bits=64):
    """Lower bound on sqrt(x), with error less than 2^(-bits)."""
    return Q(isqrt((x.numerator << (2*bits)) // x.denominator), 1 << bits)


def integer(x, up):
    return -(-x // 1) if up else x // 1


def exp_table(base, count, up):
    # Enclose exp(-1/base) by alternating sums. Iterate at 80 bits, then
    # round out to E. The table entries use unbounded Python integers here.
    u = Q(-1, base)
    scale = 1 << 80
    ratio = integer(scale*sum(u**j/factorial(j) for j in range(12+up)), up)
    y = scale
    values = []
    for _ in range(count):
        values.append((y*E+up*(scale-1))//scale)
        y = (y*ratio+up*(scale-1))//scale
    assert min(values) >= 0 and max(values) <= E
    return np.array(values, dtype=np.int64)


TABLE = [(exp_table(256, 24*256+1, up), exp_table(RES, RES//256, up))
         for up in (False, True)]


def gaussian(num, duration, up):
    """Enclose exp(-num / (2 duration D^2)) in units of E."""
    denom = 2*duration*(D*D//RES)
    k = (num+(not up)*(denom-1))//denom
    large = (k >= 24*RES)
    k = np.minimum(k, 24*RES)
    a, b = TABLE[up]
    v = (a[k >> 14]*b[k & 16383]+up*(E-1)) >> 29
    if not up:
        v[large] = 0
    return v


@cache
def rule():
    # Endpoints of enclosures at high fixed precision, for fast rescaling.
    data = []
    for x, y, a, b in gauss_panels(ORDER):
        data.append(tuple(integer(v*(1 << 60), up) for v, up in
                          [(x, False), (y, True), (a, False), (b, True)]))
    return data


@cache
def panel(left, right, up):
    """Coordinates within one D-unit of truth and directed weights."""
    size = right-left
    assert 0 < size <= 5*D
    xs, ws = [], []
    for x, y, a, b in rule():
        pos = (size*x) >> 60
        assert size*y <= (pos+1)*(1 << 60)
        xs.append(left+pos)
        ws.append((size*(b if up else a)*W+up*((D << 60)-1))//(D << 60))
    assert 0 < min(ws) <= max(ws) <= W
    return np.array(xs, dtype=np.int64), np.array(ws, dtype=np.int64)


def panels(low, high, up):
    assert -24*D <= low < high <= 24*D
    count = (high-low+5*D-1)//(5*D)
    assert count <= 4
    sides = [low+(high-low)*j//count for j in range(count+1)]
    return tuple(np.concatenate(v) for v in zip(
        *(panel(a, b, up) for a, b in zip(sides, sides[1:]))))


def edge(x, y, duration, wall, up):
    """Free or killed Gaussian, omitting the normalizing constant."""
    gap = np.abs(x[:, None]-y)
    delta = np.maximum(0, gap-2) if up else gap+2
    k = gaussian(delta*delta, duration, up)
    if wall is not None:
        a, b = wall
        # The reflection factor is increasing in both distances to the wall.
        shift = 1 if up else -1
        u = np.maximum(0, x-a+shift)
        v = np.maximum(0, y-b+shift)
        r = E-gaussian(4*u[:, None]*v, duration, not up)
        k = (k*r+up*(E-1)) >> 29
    return k


def normalize(v, exponent, up):
    """v * 2^exponent in real units. Keep at most 25 bits before a product."""
    shift = max(0, int(v.max()).bit_length()-24)
    if shift:
        v = (v+up*((1 << shift)-1)) >> shift
    assert 0 <= v.min() <= v.max() <= 1 << 24
    return v, exponent+shift


def quadrature_error():
    # The bound for one integrated variable, before reflection coefficients.
    m = ORDER
    e = Q(5**(2*m+1)*factorial(m)**3, (2*m+1)*factorial(2*m)**2)
    assert e < Q("2e-34")
    # At most 4 panels and (1+exp(2))^2 < 81 for the two incident factors.
    # A mixed product of positive rules costs at most 2 for the other rows.
    assert (1+4*e)**200 < 2
    assert 200*4*81*e*2*40 < Q("2e-27")
    return Q("2e-27")


ERROR = quadrature_error()


def tube(n, bands, walls, up):
    """Bridge from 0 to 0 in n unit steps. Consecutive band and wall sites."""
    assert 1 <= n <= 240 and len(bands) <= 200
    sites = sorted(bands)
    start, end = sites[0], sites[-1]
    assert 0 < start <= end < n and sites == list(range(start, end+1))
    assert all(start <= i <= end for i in walls)
    for i, a in walls.items():
        low, high = bands[i]
        assert a <= low and high-a <= 8*D
        if i+1 in walls:
            assert abs(walls[i+1]-a) <= D//8
    zero = np.array([0], dtype=np.int64)
    x = zero
    mass, exponent = np.array([1], dtype=np.int64), 0
    for i in sites:
        y, w = panels(*bands[i], up)
        wall = (walls[i-1], walls[i]) if i-1 in walls and i in walls else None
        k = edge(x, y, start if i == start else 1, wall, up)
        mass, exponent = normalize(mass @ k, exponent-29, up)
        mass, exponent = normalize(mass*w, exponent-31, up)
        x = y
    total = int((mass @ edge(x, zero, n-end, None, up))[0])
    # Normalization squared, including division by the free endpoint density.
    pi = PI_LO if up else PI_HI
    factor2 = Q(n, start*(n-end))/(2*pi)**len(sites)
    factor = root(factor2, 512)+Q(up, 1 << 512)
    estimate = total*Q(2)**(exponent-29)*factor
    return min(Q(1), estimate+ERROR) if up else max(Q(0), estimate-ERROR)


def round_wall(x, up):
    # Formula errors below 1/D before rounding, including radicals.
    return integer(D*x, up)+(1 if up else -1)


@cache
def ancestor(n, p, up):
    scale = 32*Q(n, 1024)**2
    assert -4 <= p <= 4
    bands = {}
    for i in range(n//2, n):
        s = Q(i, n)
        g = s*(2-s)
        center = scale*(root(12)*g+p*s)
        radius = scale*abs(root(12)+p)*root(g)
        bands[i] = round_wall(center-radius, not up), round_wall(center+radius, up)
    return bands


def child(n, p, c, saving=None, killed=False, up=True):
    """Intersect the ancestor event with a child test on the middle half."""
    assert 128 < n <= 240 and 0 <= c <= 4
    scale = 32*Q(n, 1024)**2
    bands = {} if p is None else ancestor(n, p, up).copy()
    walls = {}
    for i in range((n+3)//4, 3*n//4+1):
        s = Q(i, n)
        g = s*(1-s)
        center = scale*root(12)*g
        radius = scale*c*root(g)
        low = center-radius
        if killed:
            low -= Q(3, 2*32768)
            walls[i] = round_wall(low, False)
        if saving is not None and n-128 <= i <= 128:
            low = min(low, -2*scale*root((1-saving)*g))
        a, b = round_wall(low, not up), round_wall(center+radius, up)
        if i in bands:
            a, b = max(a, bands[i][0]), min(b, bands[i][1])
        if a >= b:
            return Q(0)
        bands[i] = a, b
    return tube(n, bands, walls, up)


def selected(n, steps=8):
    length = Q(n, 1024)
    assert 12*length**3 < Q(".1") and Q("3.46")**2 < 12 < Q("3.465")**2
    cuts = [Q(a) for a in ("0", "1", "2", "2.5", "3", "3.46", "4")]
    levels = [Q(a) for a in (".04", ".1", ".18", ".28", ".42")]
    # Common Gaussian prefactor omitted throughout this sum.
    upper = tube(n, ancestor(n, Q(-4), True), {}, True)**2
    active = upper
    lower = Q(0)
    for i, p in enumerate(cuts):
        high = tube(n, ancestor(n, p, True), {}, True)
        width = p-(cuts[i-1] if i else Q("-3.465"))
        active += width*high**2
        for j in range(steps):
            # If the parent can prune, only savings above p^2/4 - 3
            # matter in the separate upper bound for each child's saving.
            span = width
            if p == 4:
                span = root(12+4*Q(j+1, steps))+Q(1, 1 << 64)-cuts[i-1]
            test = child(n, p, root(3)+2*root(1-Q(j, steps)), killed=True)
            upper += span*high*test/steps
        if p >= cuts[-2]:
            continue
        low = tube(n, ancestor(n, p, False), {}, False)
        assert 0 < low <= high
        reward = Q(0)
        previous = Q(0)
        for r in levels:
            c = Q("3.5")-r
            assert c*c > 3
            inside = child(n, p, c, saving=r, up=False)
            base = child(n, p, c)
            reward += (r-previous)*max(Q(0), inside-base)
            previous = r
        lower += Q(".9")*(cuts[i+1]-p)*low*reward
    gain = 4*length**2*(Q(".84")*lower-Q("1.20")*upper)
    contribution = gain*root(length**3/PI_HI)
    assert lower > 0 and upper > 0 and active > 0
    assert contribution > Q("1e-25") and gain/active > Q("1.7e-19")
    if n == 192:
        assert lower > Q("1.0718e-13") and upper < Q("4.189e-14")
        assert active < Q(".002298")
        assert contribution > Q("2.56e-16") and gain/active > Q("2.43e-12")
    print(n, "mesh credit", float(lower), "bridge debit", float(upper),
          "contribution", float(contribution), "conditional", float(gain/active), flush=True)


def fresh(n):
    """No fixed winner. Compare two fully grown, optimally pruned trees."""
    assert 129 <= n <= 240
    length = Q(n, 1024)
    c = Q("3.7321")
    assert (c-2)**2 > 3 and PI_LO*Q("1.383")**2 > 6
    # log 3 = 2 atanh(1/2). Use the monotone upper bound in the note.
    log3 = sum(Q(1, (2*i+1)*4**i) for i in range(12))
    b = PI_LO**2*log3/(4*c**2*length**3)
    b = Q(b*10**6//1, 10**6)
    loss = Q("1.383")*c**2*(root(length**3)+Q(1, 1 << 64))/((1+2*b)*exp_lower(b))
    levels = (".1",) if n <= 188 else (".04", ".1", ".18", ".28", ".42", ".6")
    credit = Q(0)
    previous = Q(0)
    for r in map(Q, levels):
        z = Q("1.47")+2*root(1-r)
        assert z*z > 3
        inside = child(n, None, z, saving=r, up=False)
        base = child(n, None, z)
        credit += (r-previous)*max(Q(0), inside-base)
        previous = r
    result = 4*length**2*(Q(".84")*credit-Q("1.20")*loss)
    assert result > Q("4e-20")
    if n == 240:
        assert credit > Q("3.027e-8") and loss < Q("1.906e-8")
        assert result > Q("5.63e-10")
    if n % 4 == 0 and n <= 208:
        # Positive witnesses on full cells, negative witnesses on the grid.
        debit = sum(child(n, None, root(3)+2*root(1-Q(i, 16)), killed=True)
                    for i in range(16))/16
        assert Q(".84")*credit > Q("1.2")*debit
    return result


def adaptive():
    """Cost of forcing short, adaptively placed continuous nodes to stop."""
    step = Q(".002")
    eps = Q(".04")
    c = Q("3.7321")
    assert (c-2)**2 > 3
    # Upper bounds for the long-root rate and the 256-block window.
    limits = {
        160: ("2.6e-15", "4e-15"),
        170: ("3.3e-12", "5e-12"),
        180: ("1.1e-9", "1.6e-9"),
        190: ("1.13e-7", "1.7e-7"),
        200: ("5.5e-6", "8.2e-6"),
        210: (".00014", ".00021"),
        220: (".00216", ".00324"),
    }
    total = Q(0)
    for j in range(126, 221, 2):
        top = Q(j, 1000)
        d = (top-step)/2-step
        assert 0 < step < d < top/2
        w = c*top**2/2
        u = w*(1+eps)
        k = (d-step)**2/((1+eps)*top**2)
        geom = 1+(1-step/d)*(k/3+3*k**2/20)
        b = PI_LO**2*d*geom/(8*u*u)
        b = Q(b*10**6//1, 10**6)
        exponent = b-2*u*u/d
        exponent = Q(exponent*10**6//1, 10**6)
        assert b > 1 and exponent > 0
        norm = root(2*PI_HI*d)+Q(1, 1 << 64)
        zero = 2*u*norm/((2*eps*w)**2*exp_lower(exponent))
        term = 4*top**3*zero*c/((2*b-1)*step)
        total += Q(integer(term*10**40, True), 10**40)
        if j in limits:
            window = total*(1+(2*64+2*step)/256)
            assert total < Q(limits[j][0]) and window < Q(limits[j][1])
            print("forcing stops through", j, "/ 1000", float(total), float(window))
    assert Q(".000128")+Q(".00000033")+Q(limits[200][1]) < Q(".000137")
    assert Q(".00947")-Q(".000137") == Q(".009333")
    assert Q(".007366")+Q(limits[200][1])+Q("1e-68") < Q(".007375")


def signed_rate(length, full):
    """Per-length upper bound on one signed tree, including all levels
    below length for full bias. The cutoff estimate uses just one frontier.
    """
    assert 0 < length <= 1
    sqrt3 = root(Q(3))+Q(1, 1 << 64)
    gamma = sqrt3 if full else Q(2)
    c = sqrt3+gamma
    log3 = sum(Q(1, (2*i+1)*4**i) for i in range(12))
    b = PI_LO**2*log3/(4*c**2*length**3)
    b = Q(b*10**6//1, 10**6)
    assert b > 0
    # The sign event on [1/4,3/4] has probability asin(1/3)/pi.
    # Bound its reciprocal by 3*pi. Include the Jacobian for the layer.
    coeff = 3*PI_HI*(root(6/PI_LO)+Q(1, 1 << 64))
    power = root(length**7)+Q(1, 1 << 64)
    integral = (1-2/b+6/b**2)/b
    first = coeff*gamma*c**2*power*integral/exp_lower(b)
    if not full:
        return first
    ratio = Q(27, 64)/exp_lower(37*b/27)
    assert 0 < ratio < 1
    return first/(1-ratio)


def signed():
    """All contact tiles in the paired estimate, one tree in the direct one."""
    contacts = Q("7.13")**2*(64**2-16**2)/2
    for n, limit in [(20, "1.32e-7"), (21, "4.91e-6"), (22, ".000102"),
                     (23, ".00132")]:
        debit = contacts*signed_rate(Q(n, 100), False)
        assert debit < Q(limit)
        print("signed contact tiles", n, "/ 100", float(debit))
    for n, limit in [(28, "9e-6"), (30, ".000095"), (32, ".00062"),
                     (34, ".00288"), (36, ".0105")]:
        debit = signed_rate(Q(n, 100), True)
        assert debit < Q(limit)
        print("signed long root", n, "/ 100", float(debit))
    # With grid witnesses only on the last split level.
    assert 64*Q(3, 4)**19 <= Q(4, 3)*Q(".22")
    assert 64*Q(3, 4)**18 <= Q(4, 3)*Q(".30")
    outer = Q(".00000033")
    assert Q("-.00923967")-outer-Q(".000128")-Q(".000102") == Q("-.00947")
    assert Q("3.007462")-outer-Q(".007366")-Q(".000095")-Q("1e-68") > 3


def check():
    signed()
    adaptive()
    # Three-step bridge, positive throughout the middle step. Without
    # the height truncation this probability is 1/6 by the arcsine law.
    heights = {1: (0, 8*D), 2: (0, 8*D)}
    zero = {1: 0, 2: 0}
    a, b = (tube(3, heights, zero, up) for up in (False, True))
    assert a <= Q(1, 6) <= b and b-a < Q("1e-5")
    print("arcsine check", float(a), float(b))
    free = []
    for n in range(129, 241):
        free.append(fresh(n))
        panel.cache_clear()
    print("free nodes", len(free), "minimum bound", float(min(free)),
          "240 steps", float(free[-1]), flush=True)
    for n in range(132, 201, 4):
        selected(n, 16 if n == 200 else 8)
        panel.cache_clear()


if __name__ == "__main__":
    check()
