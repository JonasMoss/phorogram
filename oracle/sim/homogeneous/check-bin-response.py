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


pi_lo, pi_hi = Q('3.14159'), Q('3.14160')


def sqrt_up(x):
    return root(x)+Q(1, scale)


def erf_bound(x, factor, order):
    # Bound erf(x/sqrt(factor)) for x >= 0. Odd order gives a lower bound.
    assert x >= 0
    term = total = x
    for j in range(1, order+1):
        term *= -x*x/(j*factor)
        total += term/(2*j+1)
    if order % 2:
        return down(2*total/sqrt_up(pi_hi*factor))
    return up(2*total/root(pi_lo*factor))


# Homogeneous-gap §7. Common midpoints for the alternating signs.
grid = 128
midpoints = []
for i in range(-6*grid, grid):
    x = Q(2*i+1, 2*grid)
    density = down(expneg(x*x/4, False)/(2*sqrt_up(pi_hi)))
    g = erf_bound(Q('.6')-x/2, 3, 11)
    assert 0 <= g <= 1
    midpoints.append((x, density, g))


def alternating_score(d, b, mean):
    D = d+b
    # Outward bounds for A, J, C in the sign-dependent part per bin.
    A = down(root(2*d*b/pi_hi)*mean(e=1))
    A_hi = up(sqrt_up(2*d*b/pi_lo)*mean(e=1))
    J = down(b*mean(e=1, f=1)/pi_hi)
    J_hi = up(b*mean(e=1, f=1)/pi_lo)
    C = down(2*D*root(2*b/pi_hi)*(1-b/(6*D)))
    C_hi = up(2*D*sqrt_up(2*b/pi_lo)*(1-b/(6*D)))
    assert 0 < A < A_hi < 1 and 0 < J < J_hi < 1 and 0 < C < C_hi < 1
    p = erf_bound(Q('.3'), 1, 5)
    p_hi = erf_bound(Q('.3'), 1, 6)
    base = (A*expneg(Q('.09'), False)/sqrt_up(pi_hi)
            + C*(1+p)/2 - J_hi*p_hi)
    gain = Q(0)
    for x, density, g in midpoints:
        V = C_hi + (A if x < 0 else A_hi)*x
        gain += density*(max(0, -V) + g*max(0, min(2*J, 2*J-V)))
    return base + gain/grid - Q(1, grid**2)


def competitor(d, b, price, signed=False):
    D = d+b

    # T(h) = sum_{k=0}^3 (b/D)^k (1-U-V)^k / D.
    # Return E[T(h) U^(j+e/2) V^(f/2)] times pi^(e+f).
    def mean(j=0, e=0, f=0):
        return sum((b/D)**k * (-1)**i * comb(k, i) * comb(i, t)
                   * moment(j+t, e) * moment(i-t, f) / D
                   for k in range(4) for i in range(k+1) for t in range(i+1))

    N = d*mean() + 4*b*mean(j=1)
    if signed:
        N += alternating_score(d, b, mean)
    else:
        N -= b*mean(e=1, f=1)/pi_lo
        N += 2*D*root(2*b/pi_hi)*(1-b/(6*D))
    return (N-price)/D - D**2/12 - b**2/16


mu = Q('.3405')  # noise-response.md, section 2
u = Q('1.34')
beta = 2/u**3
r = Q('.83')
assert (2-beta)/(6*mu**3) < 5
assert r+Q('1.329')*u-(2-beta)/(12*mu**2) < Q('1.771')
d, b, price = map(Q, ('1.5', '2.6', '11.25'))
assert 1/(d+b) < mu
score = competitor(d, b, price)
assert score > Q('-2.05668') > Q('1.771')-mu*price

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

# Large floors, bin-response.md §4. Units of length 1, slope t.
from functools import lru_cache
from math import lcm

width, beta, keep, tilt = Q('2.61'), Q('.975'), Q(5, 14), Q('3.8')
t2 = width**3
# The extra trace pays for the contrast of the middle ramp.
# For excess length above 1/2 the ratio (1+x)/x only decreases.
for i in range(1024):
    lo, hi = Q(i, 2048), Q(i+1, 2048)
    assert (keep/(1-keep) * t2 * Q(3, 16) * hi*(1+hi)
            * (1-4*lo**2/3)**2 < 2*beta/3)


# Kernels as functions of (noise location minus field centre).
# z omits sqrt(12). dz differentiates in the centre, not the location.
@lru_cache(None)
def kernel(name, i):
    x = Q(i, 12)
    if name == 'H':
        return (-1 if x > 0 else 1)*max(Q(0), min(abs(x), 1-abs(x)))**2/2
    if abs(i) >= 18:
        return Q(0)
    a, b, c, d = [max(Q(0), x+Q(j, 2)) for j in (3, 1, -1, -3)]
    if name == 'z':
        return (a**3-3*b**3+3*c**3-d**3)/6 - (a*a-b*b-c*c+d*d)/4
    assert name == 'dz'
    return -(a*a-3*b*b+3*c*c-d*d)/2 + (a-b-c+d)/2


# Closed seven-point Newton-Cotes on each half-unit, exact to degree 6.
weights = [41, 216, 27, 272, 27, 216, 41]
for j in range(7):
    assert sum(w*Q(i, 6)**j for i, w in enumerate(weights)) == Q(840, j+1)


@lru_cache(None)
def covariance(first, second, offset):
    # offset is in half-units. Integrate over the first kernel's support.
    if abs(offset) >= 6:
        return Q(0)
    return sum(w * kernel(first, i+j) * kernel(second, i+j-6*offset)
               for i in range(-18, 18, 6) for j, w in enumerate(weights))/1680


n = 20
indices = range(-n, n)
alpha = {j: Q(min(n-j, n+j+1), n*(n+1)) for j in indices}
assert sum(alpha.values()) == 1
# Var(Y') by the Gaussian product formula.
variance = Q(0)
for i in indices:
    for j in indices:
        lag = 2*(j-i)
        variance += 24**2*alpha[i]*alpha[j]*(
            covariance('z', 'z', lag)*covariance('dz', 'dz', lag)
            + covariance('z', 'dz', lag)*covariance('dz', 'z', lag))
ez2 = 12*covariance('z', 'z', 0)
assert ez2 == Q(43, 420) and variance/12 < Q('.0284')**2
base = t2/12 + 2*beta*(2-beta)/3 + keep*beta**2*(ez2-Q('.0284'))
assert base - r*width > Q('.00669')

# Coordinates for H(0), z(j+1/2), z(j+1), dz(j+1). B is the symmetric
# matrix of the quadratic charge times twice the exponential tilt.
coords = [('H', 0)]
entries = []
running = Q(0)
for j in indices:
    running += (Q(1, 2) if j in (-1, 0) else 0) - alpha[j]
    i = len(coords)
    coords.extend([('z', 2*j+1), ('z', 2*j+2), ('dz', 2*j+2)])
    factor = 24*tilt*keep*beta**2
    entries.extend([(i, i, factor*alpha[j]), (i+1, i+2, -factor*running),
                    (i+2, i+1, -factor*running)])
assert running == 0
K = [[covariance(a, b, j-i) for b, j in coords] for a, i in coords]
size = len(K)
# Compute traces of (BK)^j and (K(BK)^j)[0,0] with integer matrices.
rows = [dict() for _ in coords]
for i, j, coeff in entries:
    if coeff:
        rows[i] = {k: coeff*x for k, x in enumerate(K[j]) if x}
den = lcm(*(x.denominator for row in rows for x in row.values()))
sparse = [[(k, int(den*x)) for k, x in row.items()] for row in rows]
power = [[int(i == j) for j in range(size)] for i in range(size)]
log_bound = Q(0)
for j in range(9):
    trace = Q(sum(row[i] for i, row in enumerate(power)), den**j)
    linear = (4*t2*beta**2*tilt**2
              * sum(x*row[0] for x, row in zip(K[0], power))/den**j)
    if j == 8:
        # Sum the remaining geometric tails starting at this even power.
        radius = Q(3, 5)
        assert 0 <= trace < radius**8 and linear >= 0
        log_bound += (trace/8+linear)/(2*(1-radius))
        break
    log_bound += (linear + (trace/j if j else 0))/2
    power = [[sum(x*power[k][i] for k, x in row) for i in range(size)]
             for row in sparse]

charge = t2/6-4*beta/3
assert log_bound < Q('3.60')
tail = expneg(1+tilt*charge-log_bound, True)/tilt
assert tail < Q('.0064')
assert base-tail > Q('.83014')*width
print('Large width risk exceeds', int((base-tail)/width*10**6)/10**6)

# Homogeneous-gap §8. Common mesh for the lower bound on the spacing cost.
@lru_cache(None)
def survival(b):
    # Maximise over four two-line barriers. phi(0) > .39894.
    best = Q(0)
    for s in map(Q, ('.6', '.8', '1', '1.2')):
        T = s*s
        if b+2*T <= 0:
            continue
        q = (b+4*T)*s
        mills = q*(q*q+5)/(q**4+6*q*q+3)
        # Lower polynomial for the integral from 0 to 1 of exp(-a*x^2).
        a = b*b*T/2
        val, term = Q(1), Q(1)
        for j in range(1, 12):
            term *= -a/j
            val += term/(2*j+1)
        if val >= 0:
            best = max(best, b+2*Q('.39894')*(
                b*b*s*val + (b+4*T)*expneg(a, False)*mills))
    return down(best)


def exponential(x):
    return expneg(-x, False) if x <= 0 else 1+x+x*x/2


h = Q('.8')
mesh = 32
step = Q(1, mesh)
assert 2*Q('3.1416')*Q('.39894')**2 < 1
assert 8*Q('.6266')**2 < Q('3.14159') < Q('3.1416') < 8*Q('.6267')**2


@lru_cache(None)
def pair_weight(i):
    # Use z in [a,b], centred location in [x,x+step], doubling by symmetry.
    a, b = i*step, (i+1)*step
    q = a-h
    area = Q('.6266')*root(a) if b < h else Q('.6267')*(root(b)+Q(1, scale))
    exponent = -(b-h)*area-b*max(q*q, (b-h)**2)/24-b*h*h/12
    total = Q(0)
    for j in range(50):
        x = j*step
        total += (survival(q/2-x-step)*survival(q/2+x)
                  * exponential(-b*(x+step)**2/2))
    return down(step**2*h*Q('.39894')*root(a)*exponential(exponent)*total/2)


def spacing(width):
    return sum(pair_weight(i)*(width-(i+1)*step) for i in range(width//step))


for width, threshold in [('.74', '.005'), ('1.58', '.052'), ('1.9', '.089'),
                         ('2.61', '.20')]:
    gain = spacing(Q(width))
    print('Spacing at', width, 'saves above', (gain*10**6//1)/10**6)
    assert gain > Q(threshold)

u = Q('1.34')
price = Q('11.8')
for start, end, b in [('0', '2.3', '2.13'), ('2.3', '2.5', '2.01'),
                      ('2.5', '2.61', '1.95')]:
    start, d, b = map(Q, (start, end, b))
    assert 1/(d+b) < mu
    saving = u*spacing(start/u**2)
    assert competitor(d, b, price) > Q('1.771')-mu*price-saving

# Price zero and the other end of each interval. For the latter, cube
# the comparison with the minimum of (2-2/u^3)/(12 mu^2) + price*mu.
for width, cap, stretch in [
    ('.75', '.005', '1.001'), ('.74', '.055', '1.012'),
    ('.70', '.27', '1.052'), ('.60', '.69', '1.106'),
    ('.50', '1.01', '1.138'), ('.40', '1.27', '1.161'),
    ('.30', '1.49', '1.178'), ('.20', '1.69', '1.192'),
    ('.10', '1.86', '1.203'),
]:
    d, price, u = map(Q, (width, cap, stretch))
    b = 3*d/10
    score = competitor(d, b, price, signed=True)
    saving = Q(0)
    if width == '.75':
        # Only needed for floors >= .74. Use the same saving at both ends.
        saving = Q('.005')
        assert spacing(Q('.74')/u**2) > saving
    print('Core', d, 'price', price, 'score above', (score*10**6//1)/10**6)
    assert score+price/(d+b)+saving > Q('2.159')
    assert u >= 1
    assert (r+Q('1.329')*u-score-saving)**3 < Q(9, 16)*(2-2/u**3)*price**2
