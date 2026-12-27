"""Exact checks for bin-response.md, homogeneous-gap.md and knot-tilt.md."""
from fractions import Fraction as Q
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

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

# Lower count bound, bin-response §5. Clear the positive denominators
# in the binwise inequality, then certify the resulting polynomials.
pi_lo, pi_hi = Q('3.14159'), Q('3.14160')


def sqrt_up(x):
    return root(x)+Q(1, scale)


def certify(poly, lo, hi, panels):
    n = len(poly)-1
    for j in range(panels):
        w = (hi-lo)/panels
        x = lo+j*w
        power = [w**i * sum(poly[k]*comb(k, i)*x**(k-i) for k in range(i, n+1))
                 for i in range(n+1)]
        assert all(sum(power[i]*Q(comb(k, i), comb(n, i)) for i in range(k+1)) > 0
                   for k in range(n+1))


t, s, c, penalty = map(Q, ('1.35', '1.1', '.66', '3.3'))
# Bin-response §5, increasing the first derivative penalty on long bins.
def clipped_count():
    t, s, c, penalty, mu = map(Q, ('.44','1.42','.648','3.18','.358'))
    long, clip, split = Q('1.55'), Q('.338'), Q('4.24')
    r = Q('.8255')
    cost = variance = Q(0)
    trace = [Q(0)]*7
    for i in range(96):
        left, right = Q(i, 64), Q(i+1, 64)
        x = (left+right)/2
        alpha = down(P((Q('2.9')*x)**2)/(1+t*x**2+s*x**4))
        assert 0 <= alpha <= 1
        moments = [(right**(j+1)-left**(j+1))/(j+1) for j in range(7)]
        cost += alpha**2*(moments[0]+t*moments[2]+s*moments[4])/pi_lo
        variance += alpha**2*moments[2]/pi_lo
        for k, coeff in enumerate([1, -Q(1, 12), Q(1, 360), -Q(1, 20160)]):
            trace[2*k] += 2*alpha*coeff*moments[2*k]/(pi_hi if coeff > 0 else pi_lo)
    z = Q('2.21')
    assert clip**2 > z*z*variance and 2*pi_lo*Q('.399')**2 > 1
    tail = 4*variance*z/(1+z*z)*Q('.399')*expneg(z*z/2, True)
    assert tail < Q('.0013')
    cost += (long-t)*tail

    def poly(u, response):
        A, B = 2520*s, 60*u
        denom = [A, 0, B+A/(12*u), 0, 1+B/(12*u)]
        out = [Q(0)]*(len(response)+5)
        for j, q in enumerate(denom):
            out[j] += penalty*q
            out[j+1] -= (c*c/u+cost+r+penalty*mu+(u-t)*clip**2)*q
            for k, f in enumerate(response):
                out[j+1+k] += f*q
        out[3] += A*(1+c/u)**2/12
        out[5] += B*(1+c/u)**2/12
        return out

    cutoff = Q('7.09')
    certify(poly(t, trace), Q(0), split, 80)
    certify(poly(long, trace), split, cutoff, 60)
    certify(poly(long, [0])[::-1], Q(0), 1/cutoff, 12)
    print('Bin density under risk .8255 exceeds .358')


clipped_count()
