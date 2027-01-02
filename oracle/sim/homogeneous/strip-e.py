"""Recompute the one-sided decision with integer comparisons.

Raw scores are upper bounds on the Brownian coefficient times 2*10^12.
Run with python3 strip-e.py strip-validation.txt.
"""

from math import factorial, prod
from fractions import Fraction
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# 4 * 2^40 * exp(-40) < 1e-4.
assert sum(Fraction(40**j, factorial(j)) for j in range(61)) > 40000 * 2**40

scores = [int(x) for x in Path(sys.argv[1]).read_text().splitlines()]
n = len(scores)
assert n == 12288
S = 2 * 10**12
assert all(-8 * S <= x < 15 * 10**17 for x in scores)
base = 152 * S
numerator = prod(max(0, base - x) for x in scores)


def denominator(a):
    # Under the null of coefficient >= -a/10^6.
    return (base + S // 10000 + a * (S // 10**6))**n


print("Draws", n)
print("Average upper in millionths, rounded up", -(-sum(scores) * 10**6 // (n * S)))
print("Final product, rounded down", numerator // denominator(0))
if numerator >= 100 * denominator(0):
    lo, hi = 0, 8 * 10**6 + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if numerator >= 100 * denominator(mid):
            lo = mid
        else:
            hi = mid
    print("99% upper confidence bound in millionths", -lo)
else:
    print("No rejection at 1% of the nonnegative null")
