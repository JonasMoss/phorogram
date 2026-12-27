"""A lower bound on the average cost for a common list at d=1.9."""
from fractions import Fraction as F
from math import isqrt


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def ceil_sqrt(num, den):
    return isqrt((num - 1) // den) + 1


def check():
    m = 1000
    d = F(19, 10)
    A = d**3 / 12
    scale = 10**15

    # Lower bounds on scale times phi(j/m). Use pi < 355/113.
    phi0 = 3989422 * (scale // 10**7)
    assert 2 * F(355, 113) * phi0**2 < scale**2
    density = []
    for j in range(8 * m + 1):
        val = scale + (-scale * j**2) // (2 * m**2 * 2**32)
        assert val > 0
        for _ in range(32):
            val = val**2 // scale
        density.append(val * phi0 // scale)

    # In units of 1/(m*scale), lower bounds on Phi(j/m)-1/2 and Q(j/m).
    mass = [0]
    for val in density[1:]:
        mass.append(mass[-1] + val)
    tails = [mass[-1] - val for val in mass]
    weights = [mass[j] * density[j + 1] for j in range(3 * m)]

    # Layers v=(i/m)^2. Round L and k up, then round Q's argument up.
    total = 0
    for i in range(1, 3 * m // 2 + 1):
        v = F(i, m)**2
        l2 = min(4, 1 + 2 * v / A)
        L = ceil_sqrt(l2.numerator * scale**2, l2.denominator)
        slope = ceil_sqrt(2 * L * scale, 1)
        k2 = 4 * v if v <= A else (v + A)**2 / A
        intercept = ceil_sqrt(k2.numerator * (m * scale)**2, k2.denominator)
        total += (2 * i - 1) * sum(
            weight * tails[min(8 * m, (intercept + slope * j + scale - 1) // scale)]
            for j, weight in enumerate(weights, 1)
        )

    bound = (A + F(16 * total, m**2 * (m * scale)**3)) / d
    assert bound > F(3135, 10000)
    print("Pair lower bound (millionths, down)", bound * 10**6 // 1)

    # Integration of last-passage correction.
    upper_pi = F(355, 113)
    n = 100
    assert m % n == 0
    r = m // n
    # V is a right sum of Q, for the integral of (s-z) phi(s) from z up.
    V = [0] * len(tails)
    for j in range(len(tails) - 2, -1, -1):
        V[j] = V[j + 1] + tails[j + 1]

    # Box indices i, j, l are left endpoints for k/2, h, y in units of 1/n.
    addition = 0
    for i in range(1, 2 * n):
        a = min(F(i, n), F(756, 1000))
        assert a**2 <= A
        l2 = min(4, 1 + 2 * F(i + 1, n)**2 / A)
        L = F(ceil_sqrt(l2.numerator * scale**2, l2.denominator), scale)
        first, second = 0, 0
        for j in range(i):
            for l in range(3 * n):
                weight = (2 * l + 1) * density[r * (2 * i + 3 + l - j)]
                end = r * (l + 2 * j + 3)
                first += weight * tails[end]
                second += weight * (l + 2 * j) * V[end]
        addition += 8 * a * (first + second / (2 * n * m * L)) / (upper_pi * L)
    addition /= n**4 * m * scale**2

    bound += addition / d
    print("Lower bound rounded down to 6 places:", bound * 10**6 // 1, "/ 1000000")
    assert bound > F(318, 1000)


if __name__ == "__main__":
    check()
