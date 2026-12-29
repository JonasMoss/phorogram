"""Rounded lower bound on noise excess for the three-floor block."""

from bisect import bisect_right
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

S, H, E = 2**30, 4096, 10**14


def ceil(a, b):
    return -(-a // b)


def root(a, b=1):
    return isqrt(a * S * S // b)


def exponential_tables():
    # Enclose exp(-j/H) up through j=30H by one-step Taylor bounds.
    lo, hi = [E], [E]
    den = 6 * H**3
    up = den - 6 * H**2 + 3 * H
    for _ in range(30 * H):
        lo.append(lo[-1] * (up - 1) // den)
        hi.append(ceil(hi[-1] * up, den))
    return lo, hi


low, high = exponential_tables()


def exp_lower(a, b):
    j = ceil(H * a, b)
    return low[j] if j < len(low) else 0


def exp_upper(a, b):
    return high[min(H * a // b, len(high) - 1)]


def check(dmin, dmax, n, target, *, moving=False, curved=False):
    # The two endpoints are in thousandths of one original unit.
    assert 0 <= dmin < dmax <= 2537
    assert not moving or dmax <= 1900
    R = n
    assert S % n == 0 and S % R == 0
    step = S // n
    t = root(dmax**3, 1000**3)
    t0 = root(dmin**3, 1000**3)
    m = root(27 * dmax**3, 16 * 1000**3) + 1
    shift = m - root(27 * dmin**3, 16 * 1000**3)
    if moving:
        m += ceil(20 * S, 1000)
    a, b = root(2, 3), root(17**2 * 2, 16**2 * 3)

    total = 0
    growth = [exp_upper((i * step) ** 2, 3 * S * S) for i in range(4 * n)]
    for i in range(-3 * n, 3 * n):
        z, Z = step * i, step * (i + 1)
        smallest, largest = max(0, z, -Z), max(-z, Z)
        at_right = max(-z - t, Z + t + 1)
        at_left = max(-z - t0, Z + t0 + 1)

        def bound(x):
            # Upper threshold u, a permitted height h, and a lower rho.
            g = ceil((a + 1) * x, S)
            u = max(0, g - t - z, ceil((b + 1) * x, S) - 9 * t // 8 - z)
            if not curved:
                return 6 * u * u, 0, 0
            h = max(0, (2 * t - g) // 16)
            rho = min(H, 4 * h * H // (u + isqrt(u * u + S * S) + 1))
            return 6 * u * u, 8 * h * h, rho

        # Suffix sums of the same lower exponential factor times powers of rho.
        last = 4 * R
        limits = [0] * (last + 1)
        suffix = [[0] * (last + 2) for _ in range(4 if curved else 1)]
        den = 3 * S * S * H
        for j in range(last, 0, -1):
            lim, offset, rho = bound(m + j * (S // R))
            limits[j] = lim
            fac = (2 * j - 1) * exp_lower(lim * (H - rho) + offset * H, den)
            for array in suffix:
                array[j] = array[j + 1] + fac
                fac *= rho

        for j in range(4 * n):
            y, Y = j * step, (j + 1) * step
            # Upper q and b (= m in these scaled integers), lower A.
            q = max(isqrt(2 * at_right**2 + Y * Y), isqrt(2 * at_left**2 + Y * Y) + shift) + 1
            if moving:
                q += ceil(37 * S, 1000)
                assert max(q, m + 4 * S) < 12 * S
            A = S * S - 2 * largest**2 - Y * Y
            tau = max(0, q - m)
            jump = max(0, A + tau * tau)
            prob = 0
            if jump:
                lim, offset, rho = bound(q)
                prob = E if lim <= y * y else exp_lower((lim - y * y) * (H - rho) + offset * H, den)

            # Keep panels 1..left and right+1..last.
            left = right = 0
            if jump:
                left = min(last, isqrt(max(0, -A)) * R // S)
                right = min(last, ceil(tau * R, S))
                assert left <= right
            split = max(0, bisect_right(limits, y * y) - 1)
            u, v = min(left, split), max(right, split)
            area = (u * u + v * v - right * right) * E
            if curved:
                p0, p1, p2, p3 = (s[u + 1] - s[left + 1] + s[v + 1] for s in suffix)
                # Degree-three Taylor lower bound at rho * y_low^2 / 3.
                x, k = j * j, 3 * n * n * H
                poly = 6 * k**3 * p0 - 6 * k * k * x * p1 + 3 * k * x * x * p2 - x**3 * p3
                area += max(0, poly) * E // (6 * k**3 * growth[j])
            else:
                s = suffix[0]
                area += (s[u + 1] - s[left + 1] + s[v + 1]) * E // growth[j]
            credit = min(0, A) * E + jump * prob + area * S * S // (R * R)
            if credit >= 0:
                density = exp_lower(2 * largest**2 + Y * Y, 2 * S * S)
            else:
                density = exp_upper(2 * smallest**2 + y * y, 2 * S * S)
            total += density * credit

    # sqrt(2)/pi > .45 by pi<3.142.
    assert 2 * 1000**2 * 100**2 > 45**2 * 3142**2
    lower = 45 * total * 10**6 // (100 * n * n * S * S * E * E)
    # Outside, 4*(4+1/4)*.4*exp(-8) < .0024.
    assert 17 * 4 * exp_upper(8, 1) * 10000 < 10 * 24 * E
    assert total > 0
    # The moving-window case also pays two costs bounded in the proof.
    result = lower - 2400
    if moving:
        # E E_0 < .034 by the second moment of the Brownian modulus.
        assert result > 62800
        assert 12**2 * 8 * 1000**2 < (34000 - 6) ** 2
        assert 32 * exp_upper(3, 1) < 2 * E
        # Each phi bound has denominator 10*E. Use Mills' inequality.
        phi5 = 4 * exp_upper(25, 2)
        phi6 = 4 * exp_upper(18, 1)
        assert (32 * phi5 + 5 * phi6) * 10**5 < 50 * E
        assert (145 + 108) * 10 * E + 37 * phi6 * 10**5 < 3000 * E
        result -= 34000 + 3000
    print(
        "Noise excess lower bound in millionths",
        result,
        "floor thousandths",
        dmin,
        dmax,
        "curved",
        curved,
        "moving",
        moving,
        flush=True,
    )
    assert result > target


if __name__ == "__main__":
    check(0, 1000, 64, 110000)
    check(1000, 1900, 128, 110000)
    check(1900, 2100, 128, 20000)
    check(2100, 2537, 128, 10000, curved=True)
    check(0, 1000, 64, 25000, moving=True)
    check(1000, 1900, 128, 25000, moving=True)
