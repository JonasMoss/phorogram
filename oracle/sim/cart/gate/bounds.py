"""Rational checks for the localization in notes/cart-gate.md. No path draws."""

from fractions import Fraction as Q
from math import isqrt


def root_upper(x):
    scale = 10**8
    return Q(isqrt(int(x * scale**2)) + 1, scale)


def exp_lower(x, order=32):
    assert x > 0
    total = term = Q(1)
    for i in range(1, order + 1):
        term *= Q(x, i)
        total += term
    return total


def check():
    # Scale S = 96 * 2^k. Grid pairs are unordered.
    assert 258**2 + Q(4 * 258, 96) < 2**17
    ratio = 4 / exp_lower(Q("1.6"))
    assert ratio < 1
    bad = 2**17 * 96**2 / exp_lower(1)**39 / (1 - ratio)
    assert bad < Q("1e-7")
    delta = Q(1, 2**20)
    assert Q(".019")**2 / (6 * delta) > 63
    strips = (4 * 200 / delta) / exp_lower(1)**63
    assert strips < Q("1e-10")
    assert 2 * Q(".019") + 4 * delta < Q(".04")
    assert 4 * delta < Q(".67") / 4

    # All scales. Bound A/sqrt(l) using 78 + 3.2 k <= 78 * 2^k.
    c = Q(3, 8)
    assert Q(".866")**2 < Q(3, 4)
    assert 4 / (1 + Q(".866")) < Q("2.15")
    assert Q(78, 96) < Q(".902")**2
    assert Q(".902") * (1 + c / 9) < 1  # parent slope
    assert root_upper(78) * (1 / Q("5.65") + c / 32) < 2  # terminal slope
    assert Q("5.65")**2 < 32
    assert Q(".902") * (1 + c / 9) < 96 * Q(".866")**2 / 8  # signed score
    assert Q(".471")**2 < Q(1, 4) - Q(1, 6)**2
    assert root_upper(78 + Q("3.2") * 23) * (root_upper(Q(1, 2)) + c / 9) < 20 * Q(".471")

    # Compare the perturbation with the midpoint loss, dividing by x².
    def perturbation(A, S, w):
        return A * (root_upper(w) + c + w * (root_upper(S) + c) / S
                    + Q("2.15") * w**2 * (root_upper(Q(S, 2)) + c) / S**2)

    worst = max(perturbation(root_upper(78 + Q("3.2") * k), 96 * 2**k, 16)
                for k in range(24))
    assert worst < Q(".232") * 16**2

    # For k = 24+j write m = 2+j. S >= Hm and A <= 13 sqrt(m).
    H = 800_000_000
    assert 96 * 2**24 >= H * 2 and 16 * 6 < H
    assert 78 + 24 * Q("3.2") <= 13**2 * 2 and Q("3.2") <= 13**2
    # Divide the bracket by sqrt(m), then replace residual inverse powers by 1.
    assert perturbation(13, H, 16) < 57 < Q(".232") * 16**2
    giant = Q(24, 2**24)
    assert giant + strips + bad < Q(".000002")
    assert Q("3.64") * 96**2 / 12 < 2800
    result = Q("3.001") * (1 - Q(".000002")) - Q(".000184") - 2800 * bad
    assert result > Q("3.0005")
    print(f"midpoint perturbation at 16 <= {float(worst):.8f} (rounded)")
    print(f"grid loss {float(bad):.5g}, strip loss {float(strips):.5g}, "
          f"giant fraction {float(giant):.5g} (rounded upper bounds)")
    print(f"conditional cost bound {float(result):.8f} (rounded)")


if __name__ == "__main__":
    check()
