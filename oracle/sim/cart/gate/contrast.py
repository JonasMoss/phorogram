"""Check the height integral for the contact family in cart-gate section 5."""
from fractions import Fraction as F
import sys


# Raw density errors include quadrature, removal of the tails and printing.
PAD = F(1, 1000000)


def verify(lines, column, count=3):
    n, q, dl, du, lu = map(F, next(lines).split())
    assert (n, q) == (64, 40) and F(2,5) < dl < du < 2 and F(2,5) < lu < 2
    q = int(q)
    data = {}
    for line in lines:
        i, w, x, y, *gains = map(F, line.split())
        assert len(gains) == count
        z = gains[column]
        assert int(i) == i and i not in data and 0 <= w <= x and min(y, z) >= 0
        low = max(0, (w-PAD)/(du+PAD))
        high = min(1, (x+PAD)/(dl-PAD))
        loose = max(0, (y-PAD)/(lu+PAD))
        gain = max(0, (z-PAD)/(du+PAD))
        assert 0 <= low <= high <= 1 and max(loose, gain) <= 1
        data[int(i)] = low, high, loose, gain
    assert sorted(data) == list(range(-4*q-1, 3*q+1))
    units = 10**12
    total = 0
    for i in range(-4*q, 3*q):
        _, u, h, s = data[i]
        _, v, _, t = data[i+1]
        w = data[i-1][0]
        z = data[i+2][0] if i+2 <= 3*q else 0
        # Extrapolate the log-concave reference probability in both directions.
        hi = min(v, (u+u*u/w)/2 if w else v, (v+v*v/z)/2 if z else v)
        # Lower bound the geometric interpolation by the harmonic one.
        lo = (s+t)/2-(t-s)**2/(6*min(s, t)) if min(s, t) else 0
        total += int(units*min(1, h/u)*max(0, lo-hi))
    return F(12*total, q*units)


if __name__ == '__main__':
    rows = sys.stdin.readlines()
    if sys.argv[1:] == ['--children']:
        child = verify(iter(rows), 0, 2)
        old = verify(iter(rows), 1, 2)
        print("Unshifted child comparison", old, float(old))
        assert old > F(8039, 10000)
        print("With the two child contacts", child, float(child))
        assert child > F(959, 1000)
        sys.exit()
    assert len(sys.argv) == 1
    payment = verify(iter(rows), 0)
    print("Before restoring the interior tests", payment)
    final = payment-9*F(25, 10**6)
    print("Lower payment in millionths", int(final*10**6))
    assert payment > F(8108, 10000) and final > F(8105, 10000)
    movement = verify(iter(rows), 1)
    print("With displacement, exterior tests only", movement)
    assert movement > F(10374, 10000)
    centered = verify(iter(rows), 2)
    print("With the centered quadratic", centered, float(centered))
    assert centered > F(135714, 100000)
