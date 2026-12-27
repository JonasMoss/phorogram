"""Rational certificate for the tracking bound in brownian-constant.md §3."""
from fractions import Fraction as F
from math import factorial

z = F(5, 3)
exp_lower = sum(z**k / factorial(k) for k in range(10))
K = z**2 + 4 * (z**2 + 3*z + 3) / exp_lower
assert K < F("10.9205")
lam = F(153, 500)
bound = lam / 2 - F(2, 5) * K * lam**4
assert bound > F("0.1147")
print("K upper, C lower (rounded for display):", float(K), float(bound))
