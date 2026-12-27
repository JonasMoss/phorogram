"""Rational certificate for the tracking bound in brownian-constant.md §3."""
from fractions import Fraction as F
from math import factorial, isqrt

S = 10**12
z = F(3, 2)


def down(x):
    return F(isqrt(x.numerator*S**2 // x.denominator), S)


def survival(x):
    """Lower bound on the Gamma(9/2, 1) survival, in units of 1/S."""
    # Alternating Taylor sum of odd order for exp(-x).
    s = F(1)
    for i in range(55, 0, -1):
        s = 1 - x*s/i
    poly = 2 + 4*x/3 + 8*x**2/15 + 16*x**3/105 + 1/(x+F(1, 2))
    return int(S * max(s, 0) * down(x/F('3.14159266')) * poly)


def correction(n=1024, m=128):
    # u in [i/n,(i+1)/n], w in [(j-1)/n,j/n], u <= w <= 1/2.
    # Round the argument up to a multiple of 1/m. Ignore arguments > 12.
    tail = [survival(F(k, m)) for k in range(12*m+1)]
    total = 0
    for j in range(3, n//2+1):
        W = j*(n-j)
        num = isqrt((z.numerator*m*n)**2 * W) + 1
        for i in range(1, j-1):
            U = i*(n-i)
            den = 2*z.denominator*U
            k = (num + den-1)//den
            if k < len(tail):
                # The cell average of w-u is (j-1-i)/n.
                total += U**3*(j-1-i)*tail[k]//(W*W)
    return F(420*total, S*n**5)


exp_lower = sum(z**k / factorial(k) for k in range(14))
I = correction()
K = z**2 + 4 * (z**2 + 3*z + 3) / exp_lower - 4*I
lam = F(159, 500)
bound = lam / 2 - F(2, 5) * K * lam**4
print("I lower, K upper, C lower (rounded):", float(I), float(K), float(bound))
assert I > F("0.3216") and K < F("9.6657")
assert bound > F("0.11946")

# Simpler bound from the single tangent alone.
t = F(5, 3)
K_one = t**2 + 4*(t**2+3*t+3)/sum(t**k/factorial(k) for k in range(10))
l_one = F(153, 500)
assert l_one/2 - F(2, 5)*K_one*l_one**4 > F("0.1147")

# Upper bound on the sample-size factor 3/(4 C^(3/2)).
assert 16*F("18.17")**2*F("0.11946")**3 > 9
