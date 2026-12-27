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
mu, r = Q('.352'), Q('.83')
cost = Q(0)
trace = [Q(0)]*7
for i in range(96):
    left, right = Q(i, 64), Q(i+1, 64)
    x = (left+right)/2
    alpha = down(P((Q('2.8')*x)**2)/(1+t*x**2+s*x**4))
    assert 0 <= alpha <= 1
    I = [(right**(j+1)-left**(j+1))/(j+1) for j in range(7)]
    cost += alpha**2*(I[0]+t*I[2]+s*I[4])/pi_lo
    for k, coeff in enumerate([1, -Q(1, 12), Q(1, 360), -Q(1, 20160)]):
        trace[2*k] += 2*alpha*coeff*I[2*k]/(pi_hi if coeff > 0 else pi_lo)


def count_poly(response):
    A, B = 2520*s, 60*t
    denom = [A, 0, B+A/(12*t), 0, 1+B/(12*t)]
    out = [Q(0)]*(len(response)+5)
    for j, q in enumerate(denom):
        out[j] += penalty*q
        out[j+1] -= (c*c/t+cost+r+penalty*mu)*q
        for k, f in enumerate(response):
            out[j+1+k] += f*q
    out[3] += A*(1+c/t)**2/12
    out[5] += B*(1+c/t)**2/12
    return out


certify(count_poly(trace), Q(0), Q(7), 70)
certify(count_poly([0])[::-1], Q(0), Q(1, 7), 10)
print('Bin density under risk .83 exceeds .352')

# Homogeneous-gap §7. Large prices, a full window, always at a minimum.
u = Q('1.32')
beta = 2/u**3
assert (2-beta)/(6*mu**3) < 5
assert r+Q('1.329')*u-(2-beta)/(12*mu**2) < Q('1.824')
series = sum(Q(1, (2*i+1)*2**i) for i in range(18))
noise = 2-sqrt_up(Q(2))/4-2*(series+Q(2, 37*2**18))/pi_lo
assert noise > Q('.8529')
full_width = Q('2.73')
assert 2/(3*full_width) < mu


def price_score(price):
    d = full_width
    return (noise+5*root(2*d**3/pi_hi)/2-price)*2/(3*d)-7*d*d/32


assert price_score(Q('9.75')) > Q('1.824')-mu*Q('9.75')

# Narrow floors. Scan a single length with 46 starts in a 50-cell block.
M = 408
D = Q('2.568')
assert (M+20)*50*Q('.00012') == D
assert 5*Q('.00012') == Q('.0006')
counts = Counter()
for shift in range(1, 46):
    counts[Q(max(0, 5-shift), 5)**2] += 46-shift
H = scan_lower(counts, 46, M)
print('New scan exceeds', int(H*10**6)/10**6)
assert H > Q('16.74')
assert (1+Q(65, 10000))**1000 > M*Q('1.415')
assert (1-Q(26, M-1))*Q(18, 20) > Q('.84')
for price, cap in [(5, Q('2.159')), (Q('9.75'), Q('1.824'))]:
    assert (Q('16.74')+Q('.84')-2*price)/D-D**2/8 > cap-mu*price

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

# The trace comparison and 3.60 log-moment bound also hold at 2.60.
smaller = Q('2.60')
base_small = base - (t2-smaller**3)/12
tail_small = expneg(1+tilt*(smaller**3/6-4*beta/3)-Q('3.60'), True)/tilt
assert smaller < width and tail_small < Q('.00726')
assert base_small-tail_small > Q('.8264')*smaller
print('Risk at floors from 2.60 exceeds .8264')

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

for floor, price in [('1.5', '9.65'), ('2', '9.50'), ('2.5', '9.27')]:
    saving = u*spacing(Q(floor)/u**2)
    assert price_score(Q(price)) > Q('1.824')-mu*Q(price)-saving

# Moving windows, homogeneous-gap §9. All retained weights are rounded
# down. Locations are conditional means, accurate to 1 / unit.
from bisect import bisect_right
from math import factorial

unit = 10**8
mass = 10**12
pl = Q('3.141592653589793238')
ph = pl+Q(1, 10**18)
angle_count = 16


def midpoint(lo, hi):
    val = int(unit*(lo+hi)/2+Q(1, 2))
    assert val-1 <= unit*lo <= unit*hi <= val+1
    return val


def normal_integrals(x):
    # exp(-x^2/2), integral from 0 to x of exp(-t^2/2).
    term = a = Q(1)
    b = x
    for j in range(1, 71):
        term *= -x*x/(2*j)
        a += term
        b += x*term/(2*j+1)
    return (a-term, a), (b-x*term/141, b)


def atoms():
    normal, rayleigh = [], []
    (el, eh), (fl, fh) = normal_integrals(Q(0))
    for i in range(34):
        l, r = Q(i, 8), Q(i+1, 8)
        (gl, gh), (hl, hh) = normal_integrals(r)
        a, b = el-gh, eh-gl
        u, v = hl-fh, hh-fl
        z = midpoint(a/v, b/u)
        m = midpoint((l*el-r*gh+u)/b, (l*eh-r*gl+v)/a)
        normal.extend([(s*z, int(mass*u/sqrt_up(2*ph))) for s in (-1, 1)])
        rayleigh.append((m, int(mass*a)))
        el, eh, fl, fh = gl, gh, hl, hh
    for law in (normal, rayleigh):
        assert all(abs(x) <= 5*unit and p > 0 for x, p in law)
        assert sum(p for _, p in law) <= mass
    return normal, rayleigh


def sine(i):
    t = pl*i/(2*angle_count)
    total = sum((-1)**j*t**(2*j+1)/factorial(2*j+1) for j in range(13))
    return total-t**25/factorial(25)-(ph-pl), total+(ph-pl)


def angles():
    cs = []
    for i in range(angle_count):
        a, b = sine(i)
        c, d = sine(i+1)
        cs.append(midpoint(2*angle_count*(c-b)/ph, 2*angle_count*(d-a)/pl))
    return list(zip(cs, reversed(cs)))

normal, rayleigh = atoms()
# Constants for the state K*Y. Bound atanh(1/sqrt(3)) by its series.
series = sum(Q(1, (2*j+1)*3**j) for j in range(20))
a = midpoint(4*series/(3*sqrt_up(2*ph)),
             4*(series+Q(3, 2*41*3**20))/(3*root(2*pl)))
Bcoef = midpoint(2/sqrt_up(3*ph), 2/root(3*pl))
base = 2-Q(3, 4)*sqrt_up(Q(2, 3))
assert 0 < a <= unit and 0 < Bcoef <= unit

# Distribution of a*(cos(theta)*R+sin(theta)*G), with a=K/sqrt(2).
# Precompute mass and first moment sums to integrate absolute values.
law = sorted((a*(c*m+s*g)//unit**2, p*q)
             for c, s in angles() for m, p in rayleigh for g, q in normal)
locations, weights, moments = [], [0], [0]
for x, p in law:
    locations.append(x)
    weights.append(weights[-1]+p)
    moments.append(moments[-1]+p*x)


def distance(x):
    i = bisect_right(locations, x)
    return (2*weights[i]-weights[-1])*x + moments[-1]-2*moments[i]


def moving_score(d):
    # V(y)=sum_j p_j |threshold_j-y| for the scaled state y.
    C = midpoint(9*root(d**3/ph)/4, 9*sqrt_up(d**3/pl)/4)
    threshold = [C+Bcoef*z//unit for z, p in normal]
    best = 0
    for _ in range(10):
        update = []
        gain = 0
        for (z, p), old in zip(normal, threshold):
            offset = a*z//unit
            plus = minus = 0
            for t, (_, q) in zip(threshold, normal):
                plus += q*distance(t-offset)
                minus += q*distance(offset-t)
            # Lower both continuations in units of 1/unit.
            plus //= angle_count*mass**3
            minus //= angle_count*mass**3
            change = C+Bcoef*z//unit + (plus-minus)//2
            update.append(change)
            gain += p*((plus+minus)//2 - abs(change-old))
        best = max(best, gain)
        threshold = update
    value = Q(best, mass*unit) - Q(1, 10**6)
    D = 5*d/4
    return (base+value)/D-D**2/12-d**2/128

# Compare the scores at zero and the top price, cubing the AM-GM bound.
for width, cap, stretch in [
    ('.92', '.01', '1.002'), ('.90', '.13', '1.027'),
    ('.85', '.42', '1.073'), ('.80', '.65', '1.102'),
    ('.75', '.84', '1.123'), ('.70', '1.02', '1.139'),
    ('.60', '1.31', '1.164'), ('.50', '1.56', '1.183'),
    ('.40', '1.77', '1.197'), ('.30', '1.96', '1.209'),
    ('.20', '2.12', '1.219'), ('.10', '2.27', '1.228'),
]:
    d, price, u = map(Q, (width, cap, stretch))
    score = moving_score(d)
    saving = Q(0)
    if width == '.92':
        # Only needed for floors >= .90. Same saving at both ends.
        saving = Q('.009')
        assert spacing(Q('.90')/u**2) > saving
    print('Window floor', width, 'zero price score above', (score*10**6//1)/10**6)
    assert score+saving > Q('2.159')
    assert u >= 1
    assert (r+Q('1.329')*u-score+price*4/(5*d)-saving)**3 < Q(9, 16)*(2-2/u**3)*price**2
