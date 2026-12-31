"""Size check for exact-label cylinders in knot-noise.md."""

from fractions import Fraction as Q
from math import factorial, isqrt, lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

G, S = 128, 10**12


def tails():
    """Twice the Gaussian upper tail at i/G within 6/S, in units 1/S."""
    a = 797884560802
    assert Q("3.141592653590") * a * a < 2 * S * S < Q("3.141592653589") * (a + 2) ** 2
    # Integrated Taylor polynomial, common denominator, Horner's rule.
    n, h = 128, 2 * G * G
    assert S * 8 * 32 ** (n + 1) < factorial(n + 1)
    den = G * h**n * factorial(n) * lcm(*range(1, 2 * n + 2, 2))
    div = [G * (-h) ** k * factorial(k) * (2 * k + 1) for k in range(n + 1)]
    assert all(den % q == 0 for q in div)
    coeff = [den // q for q in reversed(div)]
    out = []
    for i in range(8 * G + 1):
        p = 0
        for c in coeff:
            p = p * i * i + c
        assert 0 <= p * i <= 2 * den
        out.append(S - a * p * i // den)
    return out


def survival():
    """Stay in (-i/G, j/G), error below 13000/S."""
    q = tails()
    table = [[0] * (3 * G + 1) for _ in range(3 * G + 1)]
    for i in range(1, 3 * G + 1):
        for j in range(1, i + 1):
            value, sign = S, -1
            for k in range(0, len(q) - j, i + j):
                value += sign * q[j + k]
                if i + k < len(q):
                    value += sign * q[i + k]
                sign = -sign
            table[i][j] = table[j][i] = value
    return table


def check():
    t = survival()
    for m, g, upper, count in [
        (16, 8, 1711, 5 * 10**10),
        (32, 16, 987, 4 * 10**30),
        (32, 32, 282, 10**48),
        (32, 64, 85, 5 * 10**64),
    ]:
        k = isqrt((G * G * m - 1) // (g * g)) + 2
        assert ((k - 2) * g) ** 2 < G * G * m <= ((k - 1) * g) ** 2
        n = max(
            t[i + k][j + k] + t[i][j] - t[i + k][j] - t[i][j + k] + 4 * 13000
            for i in range(5 * G // 2)
            for j in range(i + 1)
        )
        p = Q(upper, 10000)
        assert Q(n, S) < p and Q(m, g * g) < (25 * p) ** 2
        assert 32000 * count * p**m < 995
        print(m, g, p, count)


if __name__ == "__main__":
    check()
