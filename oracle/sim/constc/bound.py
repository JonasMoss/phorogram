"""Rational bounds for the grid constant in constant-c.md §4."""
from fractions import Fraction as F
from math import comb, isqrt

S = 10**24
pi_lo, pi_hi = F('3.14159265'), F('3.14159266')


def down(x):
    return F(isqrt(x.numerator*S*S // x.denominator), S)


def up(x):
    return down(x) + F(1, S)


# Euler transformation of the alternating sum, with geometric remainder.
n = 24
lo, hi = F(0), F(1, 2**n)
for k in range(n):
    for j in range(k+1):
        weight = F((-1)**j * comb(k, j), 2**(k+1))
        root = down(F(1, j+1))
        a, b = weight*root, weight*(root + F(1, S))
        lo += min(a, b)
        hi += max(a, b)
gamma_lo = lo / ((up(F(2))-1)*up(2*pi_hi))
gamma_hi = hi / ((down(F(2))-1)*down(2*pi_lo))
assert gamma_lo > F('0.5825') and gamma_hi < F('0.5826')

C_lo = F('0.11946')
beta_lo = 2*C_lo*down(C_lo)/(3*pi_hi)
c_lo = 2*gamma_lo*beta_lo
assert c_lo > F('0.01020')
print("Rounded for display: gamma lower, upper", float(gamma_lo), float(gamma_hi))
print("beta lower, c lower", float(beta_lo), float(c_lo))
