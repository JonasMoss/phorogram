"""Arb certificate for the unrefined upper bound in brownian-constant.md §§3b and 3n.

Requires python-flint (tested with 0.9.0). Each subinterval is enclosed
by an Arb ball including its endpoints or bounded using monotonicity.
"""

from flint import arb, ctx

from bound import CHAIN_CUBIC, CHAIN_NOISE, CUBIC, NOISE
import longgap

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

ctx.prec = 100
pi = arb.pi()
one = arb(1)
z = 1 - 8 / (3 * pi)
beta = 4 / (3 * pi)


def ratio(t):
    return (840 + 96 * t) / 1000


def frequency_sq(t):
    return t * t * (2 + t * ratio(t))


def moment_bounds(x, mesh, weighted=False):
    """Upper bounds for (4a), separating Hermite degrees two through six."""
    S = (lambda y: (x * y).sinh() / x) if not x.is_zero() else (lambda y: y)
    den = S(one)

    def sigma(y):
        return (S(y) * S(1 - y) / den).sqrt()

    def pair(y):
        # H_2 to H_8, the convex increasing factors.
        r = S(y) / S(1 - y)
        h = S(y) * (r / den).sqrt()
        return h, h * r, h * r**2, h * r**3

    ends = [pair(y) for y in mesh[:-1]]
    rows = []
    for i, (a, b) in enumerate(zip(mesh, mesh[1:])):
        width = b - a
        mid = (a + b) / 2
        # Jensen with weights 1 and s for the concave standard deviation.
        row = [
            (
                width * sigma(mid),
                width * mid * sigma((a * a + a * b + b * b) / (3 * mid)),
            )
        ]
        if i + 1 < len(ends):
            # The singular factors at 1 never occur on distinct cells.
            for left, right in zip(ends[i], ends[i + 1]):
                row.append(
                    (
                        width * (left + right) / 2,
                        width * ((2 * a + b) * left + (a + 2 * b) * right) / 6,
                    )
                )
        rows.append(row)

    A = B = D = R = arb(0)
    gamma = 1 / (15 * pi)
    delta = gamma * 3 / 14
    weights = (8 / pi, beta, gamma, delta, 3 * z - beta - gamma - delta)
    prefix = [(arb(0), arb(0))] * 5
    for i, row in enumerate(rows):
        other = rows[-1 - i]  # reflect the second cell
        if i:
            # Strictly ordered cells, in both orders.
            for k, (coeff, (u, v), (r, s)) in enumerate(zip(weights, prefix, other)):
                A += 2 * coeff * u * r
                B += 2 * coeff * (u * s + v * r)
                D += 2 * coeff * v * s
                if weighted:
                    # For the weight 4su, undo the reflection on u.
                    # Use Jensen with the original weight for sigma.
                    # For H, r-s integrates the same secant against 1-u.
                    factor = row[0][1] if k == 0 else r - s
                    R += 8 * coeff * v * factor
        # Same cell. Use Cauchy-Schwarz and drop the ordering.
        u, v = row[0]
        r, s = other[0]
        A += 3 * u * r
        B += 3 * (u * s + v * r)
        D += 3 * v * s
        if weighted:
            R += 12 * v * v
        prefix = [(u + r, v + s) for (u, v), (r, s) in zip(prefix, row)]
    return (A, B, D, R) if weighted else (A, B, D)


def moments(groups, m):
    """Use chords in x^2 between consecutive moment bounds."""
    half = [arb(j * j) / (2 * m * m) for j in range(m + 1)]
    mesh = half + [1 - s for s in reversed(half[:-1])]
    for j in range(groups + 1):
        t = 4 * (arb(j) / groups) ** 2
        right = frequency_sq(t)
        vals = moment_bounds(right.sqrt(), mesh)
        if j:
            slope = tuple((b - a) / (right - left) for a, b in zip(prev, vals))
            yield left, prev, slope
        left, prev = right, vals


def lower(t, end, coeff):
    """Lower bound for f(t) on a cell with right endpoint end."""
    left, vals, slope = coeff
    dx = frequency_sq(t) - left
    A, B, D = (a + b * dx for a, b in zip(vals, slope))
    moment = (4 * A + t * (2 * B + t * D)) / (4 + t)
    # x/sinh x and the trace decrease in t, so use the right endpoint.
    x = frequency_sq(end).sqrt()
    base = x / x.sinh()
    ev = 3 * (x / x.tanh() - 1) / (2 * x * x)
    return (
        base
        * base.sqrt()
        * (t + t**3 * (ratio(t) * ev - moment) / 2).exp()
        / (1 + t / 4).sqrt()
    )


def upper(t):
    """Airy upper bound on the interval from the cutoff through 14."""
    u = t / arb(8).sqrt()
    d = t * t * (u / u.tanh() + t / 2)
    q = t * t.sqrt() * (1 + t)
    w = (q * q / 2).root(3)
    assert w > 3
    airy = (t + q * q / (4 * d) - 2338 * w / 1000).exp() * (
        1 + 3 * (-1562 * w / 1000).exp()
    )
    return (2 * pi).sqrt() * q * airy / (1 + t / 4).sqrt()


def variance_bound(t0, t1, m):
    """Upper bound for the conditional D^2 for every duration t0 <= t <= t1."""
    half = [arb(j * j) / (2 * m * m) for j in range(m + 1)]
    # x = sqrt(2) t. The same-side term decreases with x, so bound it
    # from above on the left. Bound the opposite-side term below on the right.
    x0, x1 = arb(2).sqrt() * t0, arb(2).sqrt() * t1
    S = (lambda y: (x0 * y).sinh() / x0) if not x0.is_zero() else (lambda y: y)
    T = lambda y: (x1 * y).sinh() / x1
    den, den1 = S(one), T(one)

    def factors(y, kernel, normalizer):
        a, b = kernel(y), kernel(1-y)
        h, r = (a**3 / (b * normalizer)).sqrt(), a / b
        return h, h*r, h*r*r, h*r**3

    # Degrees two, four, six, and an upper bound for the remaining terms.
    gamma, delta = one / (15*pi), one / (70*pi)
    weights = (beta, gamma, delta, 3*z-beta-gamma-delta)
    total = diagonal = arb(0)
    prefix, opposite = [arb(0)]*4, [arb(0)]*3
    values = [factors(y, S, den) for y in half]
    reflected = [None] + [factors(1-y, S, den) for y in half[1:]]
    for i, (a, b) in enumerate(zip(half, half[1:])):
        wa, wb = one / 2 - a, one / 2 - b
        l, r = (2 * wa + wb) * (b - a) / 6, (wa + 2 * wb) * (b - a) / 6
        mass = l + r
        center = (a * l + b * r) / mass
        for j, weight in enumerate(weights):
            if i:
                total += weight * prefix[j] * (l*reflected[i][j] + r*reflected[i+1][j])
            prefix[j] += l*values[i][j] + r*values[i+1][j]
        diagonal += mass**2 * S(center) * S(1 - center) / den
        for j, value in enumerate(factors(center, T, den1)[:3]):
            opposite[j] += mass * value
    cross = sum(w * v**2 for w, v in zip(weights, opposite))
    d = 2 * (2 * total + 3*z*diagonal - cross)
    assert d > 0
    # Apply the D^2 tilt last. It can only decrease the mean of D^2.
    # Jensen now pays only for the Green form on odd functions.
    trace = (x0/x0.tanh()-1)/(2*x0**2) if not x0.is_zero() else one/6
    penalty = t1**4 / 2 * (3*z*trace / (8*pi*pi))
    bound = d * penalty.exp()
    assert bound < one / 720
    return bound


def certify(n, groups=512, m=96):
    assert -arb.airy_ai_zero(1) > arb("2.338")
    assert -arb.airy_ai_zero(2) > arb("3.9")
    assert n % groups == n % 32 == 0
    # Both cubic cutoffs are cell boundaries in the t=4s^2 coordinate.
    cut = 4 * (arb(29) / 32) ** 2
    chain_cut = 4 * (arb(27) / 32) ** 2
    chain_gain = arb(0)
    bias_gain = noise_gain = simple_gain = tail = arb(0)
    for j, coeff in enumerate(moments(groups, m)):
        d = variance_bound(
            4 * (arb(j) / groups) ** 2, 4 * (arb(j + 1) / groups) ** 2, m
        )
        for i in range(j * n // groups, (j + 1) * n // groups):
            cell = arb(2 * i + 1, 1) / (2 * n)
            t = 4 * cell**2
            f = lower(t, 4 * (arb(i + 1) / n) ** 2, coeff)
            if i < 27 * n // 32:
                chain_gain += (chain_cut**2 - t*t) * f
            if i < 2:
                continue  # §3b omits the two initial cells, §3n keeps them
            if i < 29 * n // 32:
                bias_gain += (cut * cut - t * t) * f
            gain = one / 4 - 1 / (4 + t) - t**3 * d / (1 + t / 4) ** 2
            noise_gain += gain * f
            simple_gain += (one / 4 - 1 / (4 + t) - t**3 / (720 * (1 + t / 4) ** 2)) * f
    k = n // 8
    for i in range(k):
        cell = arb(2 * i + 1, 1) / (2 * k)
        t = cut + (14 - cut) * cell
        tail += (t * t - cut * cut) * upper(t) / t.sqrt()
    b = (
        cut**2 / 12
        - bias_gain / (3 * pi * n)
        + (14 - cut) * tail / (12 * pi * k)
        + 63 * (-arb(20)).exp() / 4
    )
    chain_b = (
        chain_cut**2 / 12
        - chain_gain / (3 * pi * n)
        + longgap.integral(chain_cut, upper)
        + 63 * (-arb(20)).exp() / 4
    )
    q0 = one / 4 - 4 * simple_gain / (pi * n)
    q = one / 4 - 4 * noise_gain / (pi * n)
    c = 3 * (b * q * q / 4).root(3)
    print("Cubic cost <=", b.upper())
    print("Cubic cost using (30) <=", chain_b.upper())
    assert 0 < chain_b < arb(CHAIN_CUBIC), "cubic cost exceeds the chain input"
    print("Noise before reflection <=", q0.upper())
    assert q0 < arb("0.219699")
    print("Noise <=", q.upper())
    print("C <=", c.upper())
    assert 0 < b < arb(CUBIC), "cubic cost exceeds the split input"
    assert 0 < q < arb(CHAIN_NOISE) < arb(NOISE), "noise exceeds the hull input"
    assert c < arb("0.272329")
    return b.upper(), q.upper(), chain_b.upper()


def split_inputs():
    cubic, noise, chain_cubic = certify(2**20, 512, 256)
    assert cubic < arb(CUBIC) and noise < arb(CHAIN_NOISE) < arb(NOISE)
    assert chain_cubic < arb(CHAIN_CUBIC)
    return CUBIC, NOISE, CHAIN_CUBIC, CHAIN_NOISE


if __name__ == "__main__":
    split_inputs()
