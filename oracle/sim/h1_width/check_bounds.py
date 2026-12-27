"""Rational checks for the new exterior inequalities. No random draws."""
from fractions import Fraction as F
from math import isqrt

def sqrt_lower(x):
    q = 10**10
    return F(isqrt(int(x*q*q)), q)

pi_upper = F(22,7)
v, s = F(83,100), F(56,100)
r = F(316,100)
assert 12*v < r*r
r2 = F(3156,1000)
assert 12*v < r2*r2
assert -v + 1/s + s*r2 < F(2724,1000)
assert F(2724,1000)-24/r2 < -F(4880,1000)
assert 6*24 > 2*r**3
L,d = F(11,2),F(23,10)
lower = sqrt_lower(2*d/pi_upper)*(2-d/(3*L))-L**2/12-d**2/16+(L-d)/L**2-24/L
assert lower > -F(4859,1000) and L-d > r
print("Large price comparator lower bound", float(lower))
s=F(7,10)
assert v+1/s+12*s*s/8 < F(2994,1000)
assert F(36-48,4)-F(16,12)-F(1,24) > F(2994,1000)-24/r
# e < 2.718282 from its Taylor series and a geometric bound on the tail.
e_hi=F(2718282,10**6)
from math import factorial
assert sum(F(1,factorial(i)) for i in range(13))+F(14,13*factorial(13)) < e_hi
# Lower bound exp(-j/2) using an upper bound on sqrt(e).
root_e=F(164873,100000)
assert root_e**2 > e_hi
total=F(0)
for j in range(1,81):
    x=500000000*sqrt_lower(2*j/pi_upper)/(j+1)/root_e**j
    # Quantise down before bounding 1-exp(-x) from below.
    x=F(int(x*10**5),10**5)
    total+=F(int((1-(1+x/64)**(-64))*10**5),10**5)
assert total>36
print("Small floor sum lower bound", float(total))
