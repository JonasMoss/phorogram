"""Rational enclosures for the strict separation. No floating-point proof steps."""
from fractions import Fraction as Q
from math import factorial, prod, isqrt

# Gamma(k+7/6)/Gamma(k) >= k^(7/6) by Jensen.
k = 20
g = Q(factorial(k-1), prod(Q(7,6)+j for j in range(k)))
assert (Q(3,2)*g)**6 * Q(2,3)**2 * k**7 / Q(22,7)**3 > Q(682,1000)**6

T = Q(53,20)
q = Q(6,25)
H = T**3*q/4
N, m, D = 1024, 128, 10**9
s = isqrt(5*D**2)
def z(i,b):
    return Q((s+b)*(N*N-i*i)-2*i*N*D,D*(N*N+i*i))
total = 0
for i in range(N):
    v = max(z(i,1)**2,z(i+1,0)**2)/6
    # Round H/(2vm) up so (1-x/D)^m <= exp(-H/(2v)). At x=D use zero.
    x = min(D, (H*D/(2*v*m)).__ceil__())
    lo = (D-x)**m//D**(m-1) if x<D else 0
    val = 2*v*(1-Q(lo,D))
    total += (D*val*N*N/(N*N+i*i)).__ceil__()
upper = (1+T**3/12-H+Q(total,D*N)*4/Q(314159,100000))/T
print('Upper bound',float(upper),'fixed-tree lower bound > 0.682')
assert upper < Q(678,1000)
