# Lower Riemann certificate using convex midpoint quadrature and rational arithmetic.
from fractions import Fraction as F
from math import isqrt

def upper_sqrt(x):
    scale = 10**10
    return F(isqrt(x.numerator*scale**2//x.denominator)+1,scale)

# Taylor polynomial of even degree in the exponential gives an upper bound
# on integral_0^x exp(-s*s/2) ds.
def twice_tail_lower(x):
    term = total = x
    for k in range(1,21):
        term *= -x*x/(2*k)
        total += term/(2*k+1)
    return 1 - root * total

root = upper_sqrt(2/F('3.14159265'))  # sqrt(2/pi), rounded up
r,t = F('0.78'),F('7.6')
lam = 9*r*r/32
n = 128
s = F(0)
for j in range(n):
    v = lam*F(2*j+1,2*n)
    x = (t+2*r)*upper_sqrt(v/t) + 2*root*upper_sqrt(r/t)
    s += twice_tail_lower(x)
cert = lam*s/n
assert cert > F('0.030004')
print(float(cert))
