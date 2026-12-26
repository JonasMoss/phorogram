"""Exact half-plane enumeration for the pilot ratio above 1/6."""
from collections import Counter
from fractions import Fraction as F


def clip(p, a, b, c):
    """Close the intersection with a + b*z + c*U > 0, or return []."""
    q = []
    for x, y in zip(p, p[1:] + p[:1]):
        u = a + b*x[0] + c*x[1]
        v = a + b*y[0] + c*y[1]
        if u >= 0:
            q.append(x)
        if u*v < 0:
            q.append(tuple(i + (j-i)*u/(u-v) for i, j in zip(x, y)))
    return q if any(a + b*z + c*U > 0 for z, U in q) else []


def add(x, y, sign=1):
    return tuple(a + sign*b for a, b in zip(x, y))


def edges(i, k, p):
    """Yield each nonempty rounding region and its affine cost."""
    mid = 2*i + k
    values = [k*(U - z*F(mid, 2)) + F(1, 2) for z, U in p]
    for m in range(min(values)//1, max(values)//1 + 1):
        q = clip(p, 1-2*m, -k*mid, 2*k)
        q = clip(q, 1+2*m, k*mid, -2*k)
        if q:
            yield q, (F(m*m, k), m*mid, -2*m)


def extend(i, k, p, cost, length=0, alternating=(0, 0, 0)):
    """k is the last singleton at rank i. Try all next singletons."""
    for l in ([1, 2, 3, 4] if k == 1 else [1]):
        for q, other in edges(i+k, l, p):
            for r, pair in edges(i, k+l, q):
                gain = add(add(cost, other), pair, -1)
                v = clip(r, *gain)
                if not v:
                    continue
                total = add(alternating, gain, (-1)**length)
                if total == (0, 0, 0) or length >= 3:
                    raise AssertionError((i, k, l, total, v))
                counts[length+1] += 1
                extend(i+k, l, v, other, length+1, total)


if __name__ == "__main__":
    counts = Counter()
    box = [(F(1, a), F(b)) for a, b in [(6, 0), (6, 1), (3, 1), (3, 0)]]
    for k in range(1, 5):
        for p, cost in edges(0, k, box):
            extend(0, k, p, cost)
    print("Positive chains by length, counting rounding regions", dict(counts))
