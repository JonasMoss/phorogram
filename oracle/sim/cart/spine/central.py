"""Rational lower sum for a restricted family of actual octave prefixes.

See cart-spine.md. This checks arithmetic conditional on the corridor
argument. Printed decimal values are for orientation only.
"""

from fractions import Fraction as Q
from math import isqrt

S = 10**14
N = 128  # bins per unit of the endpoint decrement


def root(x, up=False):
    assert x >= 0
    return Q(isqrt(int(x * S**2)) + int(up), S)


def decay(x, up=False):
    """Bracket exp(-x) by (1-x/n)^n and (1+x/n)^(-n)."""
    assert isinstance(x, Q) and 0 <= x < 2**22
    b = Q(1, 2**22) * x
    y = S / (1+b) if up else S * (1-b)
    r = -(-y.numerator // y.denominator) if up else int(y)
    for _ in range(22):
        r = (r*r + (S-1 if up else 0)) // S
    return Q(r, S)


def edge(M, gap, free):
    # Distance 2 inward from a gap endpoint, observed value -u.
    # The initial strip has width 9. Its upper edge starts at height h.
    h = 2 if free else 0
    if free:
        M = Q(0)
    assert 0 <= M <= Q(".92") and gap >= 12
    d = gap-4
    U = h + Q(".84") - 2*M - max(Q(0), M-Q(".19"))**2/Q(".84")
    slope = Q(".65") + min(U, Q(0))/d
    assert slope > 0
    total = 0
    for i in range(6*N):
        lo, hi = Q(i, N), Q(i+1, N)
        a, b = h-2*M+lo, h-2*M+hi
        if a <= 0 or U+lo <= 0:
            continue
        assert b < 9
        if free:
            start = 1-decay(2*a, True)-decay(7*(9-b), True)
        else:
            start = a-18*decay(9*(9-b), True)
        q = decay(2*(U+lo)*slope, True)
        # At both ends, one lower line of the middle trapezoid.
        middle = 1-2*q-Q("1e-7")
        if start > 0 and middle > 0:
            density = Q(".282") * decay(hi**2/4+hi**2/(2*d))
            total += start * root(middle) * density / N
    return Q(int(total*S), S)


def normal(moment):
    return 2*sum(Q(".398")*decay(Q(i+1, N)**2/2)*Q(i, N)**moment/N for i in range(N))


def main():
    # pi < 22/7. Each fixed grid gap has two near-end strips.
    assert 4*Q(22, 7)*Q(".282")**2 < 1 and 2*Q(22, 7)*Q(".398")**2 < 1
    assert 2*decay(Q(20), True) < Q("1e-7")
    prob, second = normal(0), normal(2)
    product = Q(1)
    slopes = 0
    for k in range(16, -1, -1):
        length = 28*2**k-2
        slopes += root(Q(length+2, (length-2)*length), True)
        M = slopes+Q(".224")
        gap = 14*2**k-2
        e = min(edge(M, gap, False), edge(M, gap, True))
        assert 0 < e < 1
        # One discarded interval per split, plus the final retained one.
        product *= e**(4 if k == 0 else 2)
        product *= Q(".4") * (prob if k else second)
        print(f"k={k:2}    slope <= {float(M):.8f}    edge >= {float(e):.8f} (rounded)")
    value = product * Q("3.63")/58
    print(f"Restricted lower sum (rounded) {float(value):.8g}")
    return value


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    assert main() > Q("1.29e-37")
