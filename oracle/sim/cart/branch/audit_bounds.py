"""Rational checks for the long-root CART estimates (see cart-audit.md).

This checks scalar inequalities, not the probability arguments, random
source, C++ implementation or hardware. Decimal output is diagnostic.
"""

from fractions import Fraction as Q
from math import factorial, isqrt


def sqrt_lo(x):
    """Bracket a positive rational square root to one part in 10^12 absolute."""
    x = Q(x)
    return Q(isqrt((10**24 * x.numerator) // x.denominator), 10**12)


def sqrt_hi(x):
    return sqrt_lo(x) + Q(1, 10**12)


def exp_lo(x):
    """Truncation from below, used only at nonnegative arguments."""
    assert x >= 0
    return sum(x**i / factorial(i) for i in range(101))


def sampling():
    # At each cell's birth use two bridge tails. Use 1/sqrt(2 pi) < 0.4
    # and Mills' upper bound for each truncated-normal replacement.
    queries = 250000
    band = 2 * (2 * queries + 1) / exp_lo(2 * Q("3.6")**2)
    tails = (queries + 1) * 2 * Q("0.4") / (8 * exp_lo(Q(32)))
    assert tails < Q("4e-10") and band < Q("5.6e-6")
    assert band + tails < Q("6e-6")
    assert Q("3.08") + 8 * (band + tails) < Q("3.081")
    print(f"Band and tail union bound <= {float(band + tails):.10g} (rounded)")

    # Absolute errors of the guarded density, then of a midpoint chain.
    unit = Q(1, 2**53)
    assert 8 * unit < Q("1e-15")
    err = 0
    for _ in range(16):
        err = err / Q(2) + Q("1e-15")
    err += Q(1, 2**17 * factorial(17))
    for _ in range(6):
        assert err < Q("0.01")
        err = Q("2.01") * err + Q("3e-16")
    assert err < Q("1e-12")
    jitter = Q(1, 2**44)
    assert err + jitter + 4 * unit < Q("1e-11")
    chain = 1024 + 512 / (1 - sqrt_hi(Q(1, 2)))
    assert chain < 2800 and 8 * chain + 1 < 23000
    rounding = (2 * 23000 + 3 * 8192) * unit
    assert rounding < Q("1e-11")
    path = 2800 * jitter + 62 * Q("1e-11")
    assert path < Q("1e-9")
    assert 2 * path + 46000 * unit < Q("3e-9")
    # Relative padding, including rounding of the pad itself and final add.
    # This checks headroom for six unit relative errors on normal inputs.
    pad = 16 * unit * (1 - unit)
    assert (1 + unit)**6 * (1 - pad) * (1 + unit) < 1
    assert (1 - unit)**6 * (1 + pad) * (1 - unit) > 1
    assert Q("3.63424118")**3 < 48 < Q("3.63424119")**3
    assert Q(3, 4)**20 < Q(1, 256)
    print("Sampler, midpoint and padding allowances passed")


def localization():
    # exp(-6.125 h) times 2^16 R² is at most R^(-6) for h >= 20.
    assert 2 * 129**2 + 8 * 129 <= 2**16
    log2_hi = Q("0.694")
    assert exp_lo(log2_hi) > 2
    assert (Q("6.125") - 8 * log2_hi) * 20 >= 16 * log2_hi
    u = Q("2.7")
    assert u**3 < 20 and 112 * u > 17**2
    for length, bound in [(Q(17), Q("3.6")), (Q("8.5"), Q("3.7"))]:
        assert Q("3.5") * (1 + Q(3, 8) / length) <= bound
    v = sqrt_lo(Q(3, 4))
    residual = Q("3.7") * sqrt_hi(Q(3, 4)) + Q("3.6") * Q(3, 4)
    assert residual / v < 7 < v * 112 * sqrt_lo(112) / 8
    assert 4 * 7 / (112 * sqrt_lo(112)) < Q("0.024")
    assert Q("0.5") - Q("0.524") / (1 + v) > Q("0.215")
    rhs = Q("28.8") / sqrt_lo(112) + Q("3.5") * (sqrt_hi(8) + Q(3, 8) / sqrt_lo(u))
    assert rhs < Q("13.43") < Q("0.215") * 64
    # Extra root. h/R is decreasing for h >= 20. Also u <= h.
    R = 2**20
    assert Q("3.6") * sqrt_hi(Q(20, 2 * R)) <= Q("0.012")
    dk = 28 * sqrt_hi(Q(20, 2 * R)) / (2 * R)
    v0 = sqrt_lo(1 - (Q("8.08") * 20 / R)**2)
    assert (Q("0.5") + dk) / (1 + v0) - Q("0.25") < Q("0.0001")
    assert dk / 2 < Q("0.0001")
    assert Q("0.012")**2 <= 4 * Q("0.0049") * Q("0.008")
    assert Q("0.255") / Q("0.20") <= Q("1.085")**3
    print("Oscillation, localization and extra-cut allowances passed")


def alignment():
    # Nominal length s = 1. Exterior length >= a and gap length >= g.
    a, g = Q("0.2475"), Q("0.6225")
    low, high = Q("0.875"), Q("1.125")
    assert Q("0.5") - Q("4.03") / 16 >= a and 1 - Q("6.02") / 16 >= g
    sigma2 = 1 / a - 1 / high
    assert sigma2 / 4 <= Q("0.8")
    assert Q("0.4") * sqrt_hi(sigma2) / g <= Q("1.15")
    assert Q("3.6") * (sqrt_hi(high / g) + 1) <= 9

    # Reciprocal geometry, curvature and bridge variance.
    x = Q("1.02") / 14
    v = Q("0.989")
    assert 1 - 4*x*x >= v*v
    assert 4*x / v <= Q("0.296") and 4*x / v**3 <= Q("0.302")
    assert 4 / v**3 + 48*x*x / v**5 <= Q("4.5")
    curvature = (2 * 9 * Q("0.302") + Q("7.2") * Q("4.5")) / (112 * sqrt_lo(112))
    assert Q("0.5") - curvature >= Q("0.46")
    assert 1 - Q("2.02") / (16*g) >= Q("0.79")
    assert 1/v**2 + Q("0.302")**2 * Q("2.02") / (4*14) <= Q("1.03")
    assert Q("4.4") / v <= Q("4.45")

    # Smooth slope comparison, and the sum of inverse square roots.
    assert 128**3 >= 1448**2 and Q("0.5") + x <= Q("0.573")
    assert 1/low <= Q("1.15") and Q("1.01") / low**2 <= Q("1.33")
    assert Q("3.6") * sqrt_hi(high) <= Q("3.82")
    residual = Q("3.7") * sqrt_hi(Q("0.573")) + Q("3.6") * Q("0.573")
    assert residual * sqrt_hi(high) <= Q("5.2")
    assert 1 / (low**2*v) <= Q("1.33")
    assert 2 / (low**3*v) <= Q("3.03") and Q("0.302") / low**2 <= Q("0.4")
    assert Q("3.82") / low**2 <= 5
    assert 1 / (sqrt_lo(2) - 1) <= 8 * Q("0.3025")
    print("Gap density, tilt and slope allowances passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    sampling()
    localization()
    alignment()
