"""Exact arithmetic checks for bin-response.md and homogeneous-gap.md. Run with Python 3."""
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
def block(z, counts, size):
    single=root(z*7/11)*expneg(z/2,False)/(1+z)
    ans=size*single
    for rho2,num in counts.items():
        for r in [root(rho2)+Q(1,scale),-root(rho2)]:
            ans-=num*(1+r)**2*expneg(z/(1+r),True)/(Q('3.14159')*z*root(1-rho2))
    return down(ans)
def scan_lower(counts, size, blocks):
    H = P = Q(0)
    for i in range(440, 0, -1):
        P = max(P, block(Q(i, 8), counts, size))
        H += (1-expneg(blocks*P, True))/8
    return H


H = scan_lower(pairs, len(spans), M)
print('Max squared increment exceeds',int(H*10**6)/10**6)
assert H>Q('23.5')

# The chord bound and the two competitors in homogeneous-gap.md.
# F,G solve y''=xy with initial data (1,0) and (0,1).
def airy(x, offset, derivative=False):
    total = Q(0)
    term = x**offset
    for j in range(15):
        n = 3*j + offset
        if j:
            term *= x**3 / (n*(n-1))
        last = term*n/x if derivative else term
        total += last
    return total, total + last  # successive ratios below 1/2 after j=14


c = Q('.72901')
assert airy(Q(5), 0, True)[0] > c * airy(Q(5), 1, True)[1]
area = Q(0)
for j in range(129):
    x = Q(j, 32)
    a = c * airy(x, 1)[0] / airy(x, 0)[1]
    area += (1 if j in (0, 128) else 2) * up(3/(1+a+a*a)-1) / 64
area += 3*(1-a)
assert Q('.793701')**3 > Q(1, 2)
assert 4*Q('.793701')*area/3 < Q('1.329')
print('Twice mean chord deficit below 1.329')

# Expected value of U^(j+e/2) times pi^e, U arcsine on [0,1].
def moment(j, e):
    value = Q(1+e)
    for i in range(j):
        value *= Q(2*i+e+1, 2*i+e+2)
    return value


def competitor(d, b, price, signed=False):
    D = d+b

    # T(h) = sum_{k=0}^3 (b/D)^k (1-U-V)^k / D.
    # Return E[T(h) U^(j+e/2) V^(f/2)] times pi^(e+f).
    def mean(j=0, e=0, f=0):
        return sum((b/D)**k * (-1)**i * comb(k, i) * comb(i, t)
                   * moment(j+t, e) * moment(i-t, f) / D
                   for k in range(4) for i in range(k+1) for t in range(i+1))

    pi_lo, pi_hi = Q('3.14159'), Q('3.14160')
    N = d*mean() + 4*b*mean(j=1)
    if signed:
        # a=3/5. Gaussian sign moments, rounded outwards.
        z = Q(3, 10)
        sign = 2*(z-z**3/3) / (root(pi_hi) + Q(1, scale))
        exponential = expneg(z*z, False)
        assert -Q(1, 3) + 4*Q('1.733')*(1-exponential)/pi_lo < -Q('.14')
        N += 2*root(2*d*b)*exponential*mean(e=1)/pi_hi
        N += Q('.14')*b*mean(e=1, f=1)/pi_hi
    else:
        sign = 1
        N -= b*mean(e=1, f=1)/pi_lo
    cross = 2*root(2*b/pi_hi)*sign*(1-b/(6*D))
    return (N-price)/D + cross - D**2/12 - b**2/16


mu = Q('.3405')  # noise-response.md, section 2
u = Q('1.34')
beta = 2/u**3
r = Q('.83')
assert (2-beta)/(6*mu**3) < 5
assert r+Q('1.329')*u-(2-beta)/(12*mu**2) < Q('1.771')
for d, b, price in [('2.632', '1.968', '12.3'), ('1.5', '2.6', '11.25')]:
    d, b, price = map(Q, (d, b, price))
    assert 1/(d+b) < mu
    score = competitor(d, b, price)
    print('Core', d, 'price', price, 'score above', (score*10**6//1)/10**6)
    assert score > Q('1.771')-mu*price

# Price zero and the other end of each interval. For the latter, cube
# the comparison with the minimum of (2-2/u^3)/(12 mu^2) + price*mu.
for width, cap, stretch in [
    ('.74', '.016', '1.003'), ('.70', '.24', '1.046'),
    ('.60', '.65', '1.102'), ('.50', '.96', '1.134'),
    ('.40', '1.21', '1.156'), ('.30', '1.42', '1.173'),
    ('.20', '1.61', '1.186'), ('.10', '1.77', '1.197'),
]:
    d, price, u = map(Q, (width, cap, stretch))
    b = 3*d/10
    assert competitor(d, b, Q(0), signed=True) > Q('2.159')
    score = competitor(d, b, price, signed=True)
    print('Core', d, 'price', price, 'score above', (score*10**6//1)/10**6)
    assert u >= 1
    assert (r+Q('1.329')*u-score)**3 < Q(9, 16)*(2-2/u**3)*price**2

# Single scan length, 43 starts in 48 cells. Whole-block noise in gaps.
D = Q('2.4')
M = 1160
assert (M+40)*48*Q(1, 24000) == D
assert 6*Q(1, 24000) == Q('.00025')
counts = Counter()
for shift in range(1, 43):
    counts[Q(max(0, 6-shift), 6)**2] += 43-shift
H = scan_lower(counts, 43, M)
print('New scan exceeds', int(H*10**6)/10**6)
assert H > Q('18.44')
assert (1+Q(8, 1000))**1000 > M*Q('1.415')
assert (1-Q(32, M-1))*Q(38, 40) > Q('.92')
for price, cap in [(5, Q('2.159')), (Q('11.25'), Q('1.771'))]:
    assert (Q('18.44')+Q('.92')-2*price)/D-D**2/8 > cap-mu*price
