"""Check the height integral for the contact family in cart-gate section 5."""
from fractions import Fraction as F
import sys


# Raw density errors include quadrature, removal of the tails and printing.
PAD = F(1, 1000000)


def verify(lines, movement):
    n, q, dl, du, lu = map(F, next(lines).split())
    assert (n, q) == (64, 40) and 1 < dl < du < 2 and 1 < lu < 2
    q = int(q)
    data = {}
    for line in lines:
        i, w, x, y, z, b = map(F, line.split())
        if movement:
            z = b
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
        # Extrapolate the log-concave upper polygon in both directions.
        hi = min(v, (u+u*u/w)/2 if w else v, (v+v*v/z)/2 if z else v)
        # Lower bound the geometric interpolation by the harmonic one.
        lo = (s+t)/2-(t-s)**2/(6*min(s, t)) if min(s, t) else 0
        total += int(units*min(1, h/u)*max(0, lo-hi))
    return F(12*total, q*units)


if __name__ == '__main__':
    rows = sys.stdin.readlines()
    payment = verify(iter(rows), False)
    print("Before restoring the interior tests", payment)
    final = payment-9*F(25, 10**6)
    print("Lower payment in millionths", int(final*10**6))
    assert payment > F(8108, 10000) and final > F(8105, 10000)
    movement = verify(iter(rows), True)
    print("With displacement, exterior tests only", movement)
    assert movement > F(10374, 10000)
