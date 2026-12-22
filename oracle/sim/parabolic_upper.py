"""Rational upper certificate for the single curvature-triggered split."""
from fractions import Fraction as F
from math import comb, isqrt

def down(x):
    return F(isqrt(x.numerator*10**24//x.denominator), 10**12)

T=F(18,5)
pi0=F('3.14159265')
# mu = 256/(105 sqrt(8*pi)). Round up in the exponential.
a=F(256,105)/down(8*pi0)*T*T/down(T)
b=T**3/24
# Odd Taylor polynomial in -y underestimates exp(-y) even for large y.
integral=F(0)
factor=F(1)
for k in range(32):
    if k:
        factor *= F(-1,k)
    for j in range(k+1):
        # y = a w + b w^2, w = x^(3/2) z.
        m=k+j
        moment=F(2,8+3*m)*F(2,(m+1)*(m+3))
        integral += factor*comb(k,j)*a**(k-j)*b**j*moment
assert integral>0
upper=1/T+T**2/60 - T**3*down(T*pi0/2)*integral/128
print(float(upper))
assert upper < F('0.4295')
