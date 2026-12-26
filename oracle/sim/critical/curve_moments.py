"""Exact Green-kernel check of the radial occupation transform. Standard library only."""
from fractions import Fraction as Q
from math import factorial


def kac_step(v):
    """Map v(x) to 2 integral min(x,y) exp(-y) v(y) dy.

    Entry j represents (a + b*x) exp(-j*x). Integrate each term
    on [0,x] and [x,infinity] and combine the two pieces.
    """
    out = []
    for j, (a, b) in enumerate(v, 1):
        out.append((-2*a/j**2 - 4*b/j**3, -2*b/j**2))
    return [(-sum(a for a, _ in out), Q(0)), *out]


def check(order=12):
    v = [(Q(0), Q(1))]
    moments = [Q(1)]
    for n in range(1, order + 1):
        v = kac_step(v)
        assert sum(a for a, _ in v) == 0
        # v'(0) = E[A**n]/n!, with A = integral exp(-BES3(s)) ds.
        moments.append(sum(b-j*a for j, (a, b) in enumerate(v)))
        assert moments[n] > 0
        # Multiply the alternating coefficients by I0(sqrt(8t)).
        assert sum((-1)**i * moments[i] * Q(2**(n-i), factorial(n-i)**2)
                   for i in range(n+1)) == 0
    assert moments[1] == 2 and 2*moments[2] == 6
    print(f"Checked {order} exact coefficients from the radial Green kernel.")


if __name__ == "__main__":
    check()
