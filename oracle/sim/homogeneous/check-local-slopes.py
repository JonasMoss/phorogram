"""Upper bounds for tilted dip walls in knot-noise.md. Integer arithmetic only."""
from functools import cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

D = 1000  # steps per unit of height
S = 10**10
PI, UNIT = 3141592653589, 10**12  # consecutive bounds, scaled by UNIT
assert D % 20 == 0


def up(n, d):
    return -(-n // d)


def normal(k):
    """Enclose 1/sqrt(k*pi) in units of 1/S."""
    lower = isqrt(S*S*UNIT // (k*(PI+1)))
    assert (lower+1)**2*k*PI > S*S*UNIT
    return lower, lower+1


@cache
def exponential(n, d):
    """Enclose exp(-n/d) by repeated squaring, then round to 1/S."""
    k, scale = 42, 10**32
    m = d << k
    assert 0 <= n < m
    lo, hi = scale*(m-n)//m, up(scale*m, m+n)
    for _ in range(k):
        lo, hi = lo*lo//scale, up(hi*hi, scale)
    return lo*S//scale, up(hi*S, scale)


@cache
def density(i):
    return exponential(i*i, 6*D*D)


def normal_table():
    """Upper bounds for Phi(i / (D sqrt(3))) using trapezoids."""
    result = {0: S//2}
    small, big = normal(6)
    low = high = 0
    for i in range(1, 24*D + 1):
        low += density(i-1)[0] + density(i)[0]
        high += density(i-1)[1] + density(i)[1]
        # |second derivative| of exp(-x^2/6) is at most 1/3.
        error = up(S*i, 36*D**3)
        result[i] = min(S, S//2 + up(big*(up(high, 2*D) + error), S))
        result[-i] = S//2 - small*(low//(2*D) - error)//S
    return result


@cache
def mills(i):
    """Bounds for Mills ratio at i/(D sqrt(3)), divided by sqrt(3)."""
    assert i > 0
    low, high = 0, up(D*S, i)
    for n in range(64, 0, -1):
        low, high = (D*S*S // (i*S + 3*n*D*high),
                     up(D*S*S, i*S + 3*n*D*low))
    return low, high


def convolution(row):
    # Each coefficient of the square fits in one base-2^80 digit.
    n = len(row)
    assert min(row) >= 0 and n*max(row)**2 < 1 << 80
    encoded = b"".join(x.to_bytes(10, "little") for x in row)
    product = (int.from_bytes(encoded, "little")**2).to_bytes(10*(2*n-1), "little")
    result = [int.from_bytes(product[i:i+10], "little") for i in range(0, len(product), 10)]
    assert sum(result) == sum(row)**2
    return result


def bounds(j, cdf):
    h, end = (j+19)*(D//20), 8*D
    coeff = 10**8
    low, high = normal(6)
    row = []
    for i in range(h+1, end+1):
        # Upper bound for L_H evaluated at the right endpoint.
        a, b = 3*i-4*h, 3*i-2*h
        t = 2*h-i
        if t > 0:
            correction = 3*low*density(abs(a))[0]*mills(b)[0] // (S*S)
        else:
            correction = up(3*high*density(abs(a))[1]*mills(b)[1], S*S)
        upper = min(i*S, i*cdf[a]-t*correction)
        row.append(up(coeff*upper, D*S))

    # (y+w) exp(-(y+w)^2/4) is decreasing. Use the left endpoints.
    square = convolution(row)
    mass = sum(z*t*exponential(t*t, 4*D*D)[1] for t, z in enumerate(square, 2*h))
    total = up(normal(4)[1]*mass, D**3*coeff**2*S)
    # Outside the square y+w >= 9. Bound L_H(y) by y.
    tail = up(normal(4)[1]*(2*9**3+12*9+3)*exponential(81, 4)[1], 6*S)
    return total + tail


def main():
    assert convolution([3, 0, 5, 1]) == [9, 0, 30, 6, 25, 10, 1]
    cdf = normal_table()
    values = {j: bounds(j, cdf) for j in range(1, 33)}
    for j, p in values.items():
        print("Tilted dip, level and ten-billionths:", j, p)
    assert values[1] < 1502850000 and values[3] < 1092620000
    assert values[5] < 774850000 and values[8] < 441470000
    for j, limit in ((1, 8966830000), (4, 5085990000),
                     (5, 4163000000), (8, 2205850000)):
        total = sum(values[k] for k in range(j, 33))
        assert total < limit
        print("Tilted sum from", j, total)


if __name__ == "__main__":
    main()
