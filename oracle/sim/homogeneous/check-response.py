"""Rational checks in noise-response.md, using 3.14159 < pi < 22/7."""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
from math import isqrt

def lower(x):
    n=10**10
    return F(isqrt((x*n*n).numerator//(x*n*n).denominator), n)

lo,hi=F('3.14159'),F(22,7)
r=F('.83')
d=F('2.85')
m=F('.3405')
def P(y):
    return 1-y/12+y*y/360-y**3/20160

assert 12*r*F(5,4)**2 < 16
assert P(F(16))>0 and P(F(16)) + 8*(-F(1,12)+F(16,180)-F(256,6720)) < 0
step=F(5,4000)
def term(i):
    z=(i*step)**2
    return P(12*r*z)**2/(1+3*z)
I=step*sum(F(int(term(i)*10**10),10**10) for i in range(1,1001))/hi
B=d*d/4-m*d**3/6-(d**4/576-m*d**5/2880)/3
assert B+I > F('.83036')
assert 1/m < F('2.937') and 6*r/m < F('14.63')
print("Response lower bound >",int((B+I)*10**5)/10**5)
# Upper intercept for the centred score, first for prices up to 5,
# then using the derivative at v0 on the small-bias branch.
s=F('.58')
assert r+F(10,7)+F(3,2)*F('.7')**2 < F('2.994')
assert 6*s*m-2+30*m**3>0 and 6*s*m-2<0
assert r+1/s+s/m-1/(6*m*m)<F('2.82')
L=F('2.7')
for p,C in [(F(5),F('2.994')),(F('14.63'),F('2.82'))]:
    assert (25+F('.999')-2*p)/L-L**2/8 > C-p*m
# Retain the first 55 units of the tail integral. Odd Taylor lower
# bound for exp(-z/2), reciprocal positive series upper for exp(-y).
def poly(x,n):
    u=F(1)
    for i in range(n,0,-1): u=1+x*u/i
    return u
def mills(j):
    z=F(j,16)
    y=999999*lower(2*z/hi)*poly(-z/2,137)/(1+z)
    assert y>0
    return F(int(y*10**10),10**10)
a=sum(1-1/poly(mills(j),32) for j in range(1,881))/16
assert a>25
print("Max squared normal >",int(a*10**5)/10**5)
# Continuous middle split.
b=F('.3')
T=2+b
v=2*b/T
gain=(1+4/T*(F(1,2)+2*lower(2*v)/hi+3*v/4))/T
assert gain>F('1.308')
D=F('.54')
coef=(1+(1+b)**3)/(12*T)
assert F('1.308')/D+(F(1,6)-coef)*D**2-(4/lower(lo)-lower(lo)/20)*(lower(D)+F(1,10**10))>r
print("Zero-price noise coefficient >",int(gain*10**5)/10**5)
