"""Arithmetic for (14)-(15) after the ordered-cuts comparison (13)."""

from fractions import Fraction as Q
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")


def exp_bounds(x):
    assert 0 < x < 7
    # Ratios in the omitted tail are less than one half.
    low = sum(x**j / factorial(j) for j in range(13))
    return low, low + 2 * x**13 / factorial(13)


b = Q("1.8")
u = Q("-.013")
k = 1 + 4 * b


def J(z):
    """Enclose the expected single-tent ratio on one half-line."""
    scale = 10**8
    s = isqrt((Q(1, 4) + 2 * z) * scale**2 // 1)
    a = Q(1, 2) + Q(s, scale)
    c = Q(1, 2) + Q(s + 1, scale)
    assert (a - Q(1, 2)) ** 2 <= Q(1, 4) + 2 * z < (c - Q(1, 2)) ** 2
    w0 = (a - 1) / (a - 1 + k)
    w1 = (c - 1) / (c - 1 + k)
    lo = c / (c - 1) * (1 + w0 / (k - 1)) + a / ((k - 1) * (a + k - 1)) * (
        1 - w1 * (k - 1) / (2 * k - 1)
    )
    hi = a / (a - 1) * (1 + w1 / (k - 1)) + c / ((k - 1) * (c + k - 1)) * (
        1 - w0 * (k - 1) / (2 * k - 1)
    )
    return lo, hi


low, high = (sum((b - j * u) * J(b + j * u)[i] for j in (1, -1)) / (2 * b) for i in range(2))
L, U = Q(".56089"), Q(".56091")
assert exp_bounds(L)[1] < low < high < exp_bounds(U)[0]
th, y, v = Q("2.5"), Q("1.19"), Q(".027")
for bound in L, U:
    C = th / 24 + bound / th
    alpha = C + th * b * v + y * v / 2
    beta = y / 2 + th * u - C
    assert alpha < Q(".466096")
    assert Q(".2339") < beta < Q(".234")
    assert abs(beta - alpha / 2) < Q(".001")
    assert alpha + (beta - alpha / 2) ** 2 / (2 * beta) < Q(".46610")
assert Q("1.845") > exp_bounds(Q(".61247"))[1]
r = Q(".962")
p = 1 - r
assert r * (Q("2.73") / 24 + Q(".61247") / Q("2.73")) + p * (Q("2.73") + y) > Q(".4742")
# Bound the Gaussian tail in the convex interpolation, using pi > 3.
assert Q(".4083") ** 2 * 6 > 1
assert Q(".4083") < Q(".002") * (2 + 8 * y * y) * exp_bounds(2 * y * y)[0]
# Reduce to rho = r and compare the constant, reciprocal and linear terms.
assert Q(".3647") * Q("2.537") > Q(".925")
assert (Q("2.537") / r) ** 3 > 16
assert Q(".925") > Q(".96") ** 2
assert Q(".4762") / (2 * Q(".96")) + Q(".74") / (4 * Q(".925") ** 2) < 4 * Q(".925") / 6
assert Q(".9808") ** 2 < r and Q("1.014") ** 2 > 1 + v
assert Q(".9808") * Q(".4762") - Q(".46610") - Q(".002") * Q("1.014") > -Q(".00108")
assert 3 * p / (16 * r) - 3 * 2 * v / (32 * (1 - v)) > Q(".00220")
assert (1 - 3 * v**2 - 2 * v**3 - r * r * (1 + 2 * p)) / 12 > Q(".000166")
assert Q(".00108") ** 2 < 4 * Q(".00220") * Q(".000166")
# Halving the count-weighted distribution at a median and applying Jensen.
assert Q(9, 16) * (1 + 3 * v**2) > Q(".826083") ** 3
assert Q(9, 16) < Q(".825482") ** 3
assert Q(".826083") - Q(".825482") > Q(".00060")
assert Q(".826083") - Q(".8255") > Q(".00058")
print("Signed displacement check passed")
