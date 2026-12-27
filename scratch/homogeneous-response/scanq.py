"""Exact arithmetic checks for bin-response.md. Run with Python 3."""
from fractions import Fraction as Q
from math import comb, isqrt

# Floor. Bound the expected excess by the lower Mills inequality.
d=Q('2.632')
var=d/40
pen=d*d/6-4/(3*d)
z2=pen**2/var
assert pen>0
# exp(z^2/2) >= sum_{j=0}^20 (z^2/2)^j/j!
e=Q(1)
for j in range(20,0,-1):
    e=1+e*z2/(2*j)
slack=d*d/12+2/(3*d)-Q('.83')
assert slack>0 and slack**2*(1+z2)**2*2*Q('3.14159')*e**2>var
print('Width bound passed')

# Price. Multiply F(l)-b by l(C+l^2/(10t)), then use Bernstein
# coefficients on each subinterval. Coefficients in increasing degrees.
p=Q('13.35')
a=Q('.10135')
t=Q('3.8')
c=Q('.688')
C=1-2*a
b=Q('.8407')
k=Q('3.77')
coeff=[a*p*C,-b*C,a*p/(10*t),((C+c/t)**2-4*a*C)/12-b/(10*t),0,-4*a/(120*t)]
def bernstein(u,v):
    h=[sum(coeff[i]*comb(i,j)*u**(i-j)*(v-u)**j for i in range(j,6)) for j in range(6)]
    return [sum(h[j]*Q(comb(i,j),comb(5,j)) for j in range(i+1)) for i in range(6)]
assert min(min(bernstein(k*i/100,k*(i+1)/100)) for i in range(100))>0
assert k*k/12*(1+c/t)**2/(1+k*k/(10*t))-a*p/k>b
def P(y):
    return 1-y/12+y*y/360-y**3/20160
step=Q(5,8000)
def term(i):
    x=i*step
    return P(Q('9.96')*x*x)**2/(1/C+t*x*x)
S=step*sum(Q(int(term(i)*10**10),10**10) for i in range(1,2001))*7/22
assert S+b-c*c/t>Q('.8309')
print('Price contradiction exceeds',int((S+b-c*c/t)*10**6)/10**6)

# Tiny floors. Bonferroni within one block, independence across blocks.
from collections import Counter
from math import isqrt
D=Q('2.58')
M=12700
h=Q(1,150000)
assert (M+200)*30*h==D and 3*h==Q('.00002')
assert (1+Q(21,1000))**1000>M*2**15
assert (1-Q(84,M-1))*Q(198,200)>Q('.98')
for price,cap in [(5,Q('2.994')),(p,Q('2.82'))]:
    assert (Q('23.5')+Q('.98')-2*price)/D-D*D/8 > cap-price*Q('.3405')

# Round outwards on a fixed denominator.
scale=10**20
def down(x):
    return Q(x.numerator*scale//x.denominator,scale)
def up(x):
    return -down(-x)
def root(x):
    return Q(isqrt(x.numerator*scale**2//x.denominator),scale)
def expneg(x,upper):
    # 1-u <= exp(-u) <= 1/(1+u)
    u=x/2**30
    assert 0<=u<1
    rnd=up if upper else down
    v=rnd(1/(1+u) if upper else 1-u)
    for _ in range(30):
        v=rnd(v*v)
    return v

spans=[set(range(i,i+j)) for j in (3,4) for i in range(31-j)]
assert len(spans)==55
pairs=Counter(Q(len(x&y)**2,len(x)*len(y)) for i,x in enumerate(spans) for y in spans[:i])
def block(z):
    single=root(z*7/11)*expneg(z/2,False)/(1+z)
    ans=55*single
    for rho2,num in pairs.items():
        for r in [root(rho2)+Q(1,scale),-root(rho2)]:
            ans-=num*(1+r)**2*expneg(z/(1+r),True)/(Q('3.14159')*z*root(1-rho2))
    return down(ans)
P=Q(0)
ms=[60,100,120,150,200,300,400,500,600,700,800,900,1000,1100,1200,1400]; H={m:Q(0) for m in ms}
for i in range(440,0,-1):
 P=max(P,block(Q(i,8)))
 for m in ms:
  H[m]+=(1-expneg(m*P,True))/8
for m in ms: print(m,float(H[m]))
