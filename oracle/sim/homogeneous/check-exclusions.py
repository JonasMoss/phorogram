"""Rational checks for gap-analytic.md. No random sampling or external libraries."""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
from math import isqrt

def exp_poly(x, n):
    p = F(1)
    for i in range(n, 0, -1):
        p = 1 + p*x/i
    return p

def mills_count(j):
    z = F(j,4)
    scale = 10**10
    # 2/pi > 7/11 by pi < 22/7
    r = z*7/11*scale**2
    root = F(isqrt(r.numerator//r.denominator),scale)
    # Odd Taylor truncation underestimates the exponential at negative arguments.
    y = 4000000 * root * exp_poly(-z/2,137) / (z+1)
    assert y > 0
    # Round down the argument to keep rational powers small.
    return F(int(y*scale),scale)

# exp(-y) <= 1 / sum_{i=0}^32 y^i/i!, y >= 0
lower = sum(1-1/exp_poly(mills_count(j),32) for j in range(1,241))/4
assert lower > F('27.58')
r = F('.83')
assert (6*r)**2*12*r < F('15.717')**2
assert 12*r < F('3.156')**2
s = F('.56')
assert -r+1/s+s*F('3.156') < F('2.724')
assert 6*s/F('3.16') - 2 + 30/F('3.16')**3 > 0
assert r+1/F('.7')+F('1.5')*F('.7')**2 < F('2.994')
for p,B in [(F(5),F('2.994')),(F('15.72'),F('2.724'))]:
    assert (F('27.58')-2*p)/3-F(3,4)-F(1,6) > B-p/F('3.16')
print("All checks passed. E max squared normal exceeds", int(lower*100000)/100000)
