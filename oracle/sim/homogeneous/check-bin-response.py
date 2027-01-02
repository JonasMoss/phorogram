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


def count_poly(t, s, c, penalty, width, mu, r, long, clip=0):
    assert long >= t
    cost = variance = Q(0)
    trace = [Q(0)]*7
    for i in range(96):
        left, right = Q(i, 64), Q(i+1, 64)
        x = (left+right)/2
        alpha = down(P((width*x)**2)/(1+t*x**2+s*x**4))
        assert 0 <= alpha <= 1
        moments = [(right**(j+1)-left**(j+1))/(j+1) for j in range(7)]
        cost += alpha**2*(moments[0]+t*moments[2]+s*moments[4])/pi_lo
        variance += alpha**2*moments[2]/pi_lo
        for k, coeff in enumerate([1, -Q(1, 12), Q(1, 360), -Q(1, 20160)]):
            trace[2*k] += 2*alpha*coeff*moments[2*k]/(pi_hi if coeff > 0 else pi_lo)
    if long > t:
        # Limit the extra derivative cost outside the chosen long bins.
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

    return poly(t, trace), poly(long, trace), poly(long, [0])[::-1]


mu, r = Q('.352'), Q('.83')
short, _, far = count_poly(Q('1.35'), Q('1.1'), Q('.66'), Q('3.3'), Q('2.8'),
                           mu, r, Q('1.35'))
certify(short, Q(0), Q(7), 70)
certify(far, Q(0), Q(1, 7), 10)
print('Bin density under risk .83 exceeds .352')

short, middle, far = count_poly(Q('.44'), Q('1.42'), Q('.648'), Q('3.18'), Q('2.9'),
                                Q('.358'), Q('.8255'), Q('1.55'), Q('.338'))
split, cutoff = Q('4.24'), Q('7.09')
certify(short, Q(0), split, 80)
certify(middle, split, cutoff, 60)
certify(far, Q(0), 1/cutoff, 12)
print('Bin density under risk .8255 exceeds .358')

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


# A window of length one with endpoint information. All bounds below
# use scaled integer intervals. No floating-point decisions certify a bound.
class I:
    __slots__ = ('lo', 'hi')
    S = 10**22

    def __init__(self, lo, hi=None):
        if hi is None:
            x = Q(lo)*self.S
            self.lo, self.hi = x//1, -((-x)//1)
        else:
            self.lo, self.hi = lo, hi
        assert type(self.lo) is int and type(self.hi) is int and self.lo <= self.hi

    def __add__(self, y):
        if not isinstance(y, I):
            y = I(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int) and y >= 0:
            return I(self.lo*y, self.hi*y)
        if not isinstance(y, I):
            y = I(y)
        p = (self.lo*y.lo, self.hi*y.lo, self.lo*y.hi, self.hi*y.hi)
        return I(min(p)//self.S, -((-max(p))//self.S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, int) and y > 0:
            return I(self.lo//y, -((-self.hi)//y))
        if not isinstance(y, I):
            y = I(y)
        assert y.lo > 0
        return self * I(self.S**2//y.hi, -((-self.S**2)//y.lo))

    def sqrt(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*self.S), isqrt(self.hi*self.S)+1)


# e(x) and J(x) = integral of e from x to infinity, x nonnegative.
@lru_cache(None)
def gauss_tail(x):
    assert 0 <= x <= 9
    a = b = power = Q(1)
    for j in range(1, 181):
        power *= -x*x/(2*j)
        a += power
        b += power/(2*j+1)
    assert power < Q(1, 10**25)
    e = I(I(a-power).lo, I(a).hi)
    integral = I(I(x*(b-power/361)).lo, I(x*b).hi)
    return e, half_normal-integral


half_normal = (I(I(pl).lo, I(ph).hi)/2).sqrt()


def normal_grid(rate):
    # Symmetric mean-preserving contraction. Collapse the remaining mass to 0.
    pairs = []
    for j in range(5*rate):
        x, y = Q(j, rate), Q(j+1, rate)
        ex, fx = gauss_tail(x)
        ey, fy = gauss_tail(y)
        p = (fx-fy)/(2*half_normal)
        u = (ex-ey)/(fx-fy)
        pairs.extend([(s*u.lo, p.lo) for s in (-1, 1)])
    rest = I.S-sum(p for _, p in pairs)
    assert rest > 0 and min(p for _, p in pairs) > 0
    return pairs + [(0, rest)]


def bridge_tails(b, x):
    e, j = gauss_tail(x)
    first = x*e+j
    second = (x*x+2)*e
    one = (e+b*j)/2
    mixed = (first+b*e)/2
    two = one-(second/3-b*b*e-(x**3/3-b*b*x)*j)/4
    return e, first, second, one, mixed, two


def bridge_cells(b):
    start = abs(b)
    assert start*8 == int(start*8)
    left = bridge_tails(b, start)
    norm = left[0]
    for i in range(int(start*8)+1, 54):
        right = bridge_tails(b, Q(i, 8)) if i <= 52 else [I(0)]*6
        prob, c, cc, p, cp, pp = [(x-y)/norm for x, y in zip(left, right)]
        left = right
        c, cc, p, cp, pp = [x/prob for x in (c, cc, p, cp, pp)]
        mean = (c+b)/2
        yield prob, mean, p, (cc-c*c)/4, pp-p*p, (cp-c*p)/2, (p*p*p/pp).sqrt()


# W is convex, nonnegative and 20-Lipschitz. Linear interpolation on
# [-5,5] at step 1/8, extended linearly at both ends.
rate = 8
size_w = 10*rate+1
S = I.S
ga = normal_grid(4)
za = normal_grid(4)
drifts = [Q(k, 4) for k in [-16, -12, -10, *range(-8, 5), 6, 8, 12]]


def bridge_action(s, b, z, cells):
    # Collect the quadratic in y and the linear operator on W values.
    v = z-s*b
    aa = dd = ff = cross = length = cube = I(0)
    weights = [0]*size_w
    for prob, m, p, vm, vu, mu, sigma in cells:
        x = s*m+v*p
        vx = vm+v*v*vu+2*s*v*mu
        xu = s*mu+v*vu
        h = 1+p
        inv = I(1)/h
        a = inv+vu*inv*inv/2
        aa += prob*a
        dd += prob*(2*a*x-xu*inv)
        ff += prob*(a*x*x-xu*x*inv+vx+((z-x)*(z-x)+p)/2)
        cross += prob*(2*p*z-h*x-xu)
        cube += prob*(h*h*h+(4+2*p)*vu)/12
        length += prob*h
        # Lower bound for E W. Use lower cell mass, then pay for
        # replacing z-x by its lower endpoint and rounding the argument.
        q = z-x
        ff -= prob*I(20*(q.hi-q.lo+1), 20*(q.hi-q.lo+1))
        for g, pg in ga:
            loc = rate*(q.lo+sigma.lo*g//S+5*S)
            i = min(max(loc//S, 0),size_w-2)
            offset = loc-i*S
            wt = pg*prob.lo
            weights[i] += wt*(S-offset)
            weights[i+1] += wt*offset
    return aa, dd, ff, cross, length, cube, weights


def make_actions():
    actions = [[] for _ in za]
    for b in drifts:
        cells = list(bridge_cells(b))
        for i, (z, _) in enumerate(za):
            for sign in (-1, 1):
                actions[i].append(bridge_action(sign, b, I(z, z), cells))
    return actions


def quadratic_min(a, b, c, left, right):
    assert a > 0
    if left is not None and 2*a*left >= -b:
        return a*left*left+b*left+c
    if right is not None and 2*a*right <= -b:
        return a*right*right+b*right+c
    return c-b*b/(4*a)


def bellman_bound(actions, t, price, target):
    # Construct W by iteration. Only the final all-state check is used.
    # loss pays for rounding the linear coefficient at either sign of y.
    polys = []
    for row in actions:
        poly = []
        for aa, dd, ff, cross, length, cube, weights in row:
            d = dd+t*length
            f = ff+t*cross-t*t*cube-target*length-price
            loss = d.hi-d.lo
            poly.append((aa.lo-S//2-loss, d.lo, f.lo-loss, weights))
        polys.append(poly)
    center = size_w//2
    w = [50*S]*size_w

    def returns():
        # Interpolation weights include two masses and one offset (scale S**3).
        return [[(a, b, c+sum(x*v for x,v in zip(weights, w))//S**3)
                 for a, b, c, weights in row] for row in polys]

    for _ in range(10):
        values = returns()
        nxt = [sum(p*max((a*j+rate*b)*j+rate*rate*c for a, b, c in row)
                   for row, (_, p) in zip(values, za))//(S*rate**2)
               for j in range(-center,center+1)]
        w = [50*S+v-nxt[center] for v in nxt]
    slopes = [rate*(v-u) for u,v in zip(w,w[1:])]
    assert slopes == sorted(slopes)
    assert -20*S <= slopes[0] <= 0 <= slopes[-1] <= 20*S and min(w) >= 0
    values = returns()
    margin = []
    for i,slope in enumerate(slopes):
        j = 2*(i-center)+1

        def evaluate(poly):
            a, b, c = poly
            return (a*j+2*rate*b)*j+4*rate**2*c

        coeff = [0, 0, 0]
        for row, (_, p) in zip(values, za):
            for k, v in enumerate(max(row, key=evaluate)):
                coeff[k] += p*v
        a, b, c = [Q(v, S**2) for v in coeff]
        l = Q(i-center, rate)
        margin.append(quadratic_min(a, b-Q(slope, S), c+(slope*l-w[i])/S,
                                     l if i else None,
                                     l+Q(1,rate) if i<len(slopes)-1 else None))
    return min(margin)


actions = make_actions()


def check_bridge(t, p, target):
    margin = bellman_bound(actions, t, I(p), I(target))
    assert margin > 0, (t.lo, p, target, margin)
    print('Bridge t (millionths), price, score, margin (millionths)',
          t.lo*10**6//S, p, target, margin*10**6//1)


# Homogeneous-gap §10. Test at the top price and interpolate the stretch.
for d, p, u, target, cutoff, saving in [
    ('1.02', '.005', '1.001', '2.1867', '1', '.0128'),
    ('1', '.09', '1.019', '2.1051', '.95', '.009'),
    ('.95', '.32', '1.059', '1.8912', '0', '0'),
    ('.90', '.58', '1.093', '1.6532', '0', '0'),
    ('.85', '.79', '1.117', '1.4718', '0', '0'),
    ('.80', '.96', '1.133', '1.3200', '0', '0'),
    ('.75', '1.12', '1.148', '1.1803', '0', '0'),
    ('.70', '1.27', '1.160', '1.0533', '0', '0'),
    ('.60', '1.54', '1.181', '.8304', '0', '0'),
    ('.50', '1.78', '1.198', '.6400', '0', '0'),
    ('.40', '1.97', '1.210', '.4798', '0', '0'),
    ('.30', '2.16', '1.221', '.3362', '0', '0'),
    ('.20', '2.32', '1.230', '.2112', '0', '0'),
    ('.10', '2.45', '1.237', '.1004', '0', '0'),
]:
    d, p, u, target, cutoff, saving = map(Q, (d, p, u, target, cutoff, saving))
    check_bridge(I(d**3).sqrt(), p, target)
    assert u >= 1 and spacing(cutoff/u**2) >= saving
    assert target+p/2 > d*(Q('2.159')-saving)
    assert (r+Q('1.329')*u-target/d-saving)**3 < Q(9,16)*(2-2/u**3)*p**2


# Knot-tilt, unrestricted counts. D = L / delta.
def cube_up(x):
    a, b = 0, 10**7
    assert 0 <= x < 1000
    while b-a > 1:
        m = (a+b)//2
        if m**3*x.denominator >= 10**18*x.numerator:
            b = m
        else:
            a = m
    return Q(b, 10**6)


marks = [(Q(s), Q(value)) for s, value in [
    ('0','2.01'), ('.48','2.048'), ('.8','2.115'),
    ('.85','2.13'), ('.87','2.137')]]
for s, value in marks:
    check_bridge(I(s), 0, value)

eps = Q('.001')
assert Q('.91')**3 < Q('.869')**2 and Q('.62')**3 < Q('.489')**2
assert spacing(Q('1.35')) > Q('.032')
assert Q('1.329')**3*2 < Q('1.675')**3
for i in range(8690):
    left, right = Q(i, 10000), Q(i+1, 10000)
    lower = max(value-max((right**2-s**2)/3, (s-left)*Q('1.329')*cube_up(2/(s+left))
                          if s > left else 0)
                for s, value in marks)
    w = cube_up(2*right/(right**2+2))
    assert Q('1.35')*w*w < 1
    assert lower > Q(7,6)+Q('1.297')*right*w+eps
    if right <= Q('.489'):
        assert lower > 1+Q('1.675')*cube_up(right**2)+eps

for price, alpha, width in [
    ('1.25','1.00','.56'), ('1.5','.82','.46'), ('1.75','.64','.36'),
    ('2','.465','.27'), ('2.25','.29','.16'), ('2.5','.12','.065'),
    ('2.6','.05','.025')]:
    p, target, d = map(Q, (price, alpha, width))
    check_bridge(I(0), p, target)
    assert target-d**3/3 > Q('1.675')*d+eps
print('Unrestricted count noise bounds passed')

# Bin-response §6. A band-limited filter and the inverse unit average.
rho = I('.99')
pi = I(I(pl).lo, I(ph).hi)
k, c = I('.8028'), I('.62')


def check_curvature():
    # - (sinc^2)'(x) <= 2x/3 - 8x^3/45 + 2x^5/105 for 0 <= x <= 2.
    # Enclose each signed monomial on a mesh.
    for j in range(10000):
        x, y = Q(j, 5000), Q(j+1, 5000)
        assert 2*y/3 - 8*x**3/45 + 2*y**5/105 < Q('.55')
    second = I('.30') + I('2.56')/6
    assert (I('.55')*pi*rho*rho*second/2).hi < c.lo


def spectral_values(u):
    x = pi*rho*u/2
    xx = x*x
    # sinc and cosine, including a bracket for the alternating tails.
    b = co = I(1)
    for j in range(14, 0, -1):
        b = 1-xx*b/(2*j*(2*j+1))
        co = 1-xx*co/(2*j*(2*j-1))
    assert xx.hi < 3*S
    b, co = I(b.lo-1, b.hi), I(co.lo-1, co.hi)
    a = I('.94')-I('.64')*u*u*u*u
    # p = x cot x, p(2x) by duplication.
    p = co/b
    p2 = (2*co*co-1)/(b*co)
    slope = (1-b*co)/(x*b*b) if u.lo else I(0)
    return a, b*b, 1-co*co, slope, p*p-(1+p2)/2


def spectral_bounds(n):
    # Enclose monotone factors by their two endpoint intervals.
    assert Q(3**15, factorial(30)) < Q(1, S)
    T = base = derivative = variance = odd = even = I(0)
    left = spectral_values(I(0))
    for j in range(1, n+1):
        u = I(Q(j, n))
        right = spectral_values(u)
        a, b2, sin2, slope, diag = [
            I(min(x.lo, y.lo), max(x.hi, y.hi)) for x, y in zip(left, right)]
        left = right
        T += a*b2
        base += (2*a-a*a)*b2
        panel = I(I(Q(j-1, n)).lo, u.hi)
        derivative += panel*panel*panel*panel*b2
        variance += 4*a*a*sin2
        odd += a*a*b2*slope*slope/4
        even += a*a*b2*diag
    derivative = 2*rho*(I('.30')*left[1]+I('2.56')*derivative/n)
    assert derivative.lo > k.hi
    return tuple(rho*v/n for v in (T, base, variance, odd, even))


def hat_weights(rate, end):
    # Integrals of piecewise linear basis functions against the normal law.
    half = [I(0) for _ in range(end*rate+1)]
    e, f = gauss_tail(Q(0))
    for j in range(1, len(half)):
        g, h = gauss_tail(Q(j, rate))
        p, m = (f-h)/(2*half_normal), (e-g)/(2*half_normal)
        half[j-1] += j*p-rate*m
        half[j] += rate*m-(j-1)*p
        e, f = g, h
    assert min(w.lo for w in half) >= 0
    return half


def gap_cost(t, T, even, odd, weights, rate, end):
    # Convex in x, convex in y after adding 6*odd*y^2.
    xs = [(2*w, 2*T-k+even*i*i/(rate*rate)) for i, w in enumerate(weights)]
    total = I(0)
    sigma = odd.sqrt()
    for j in range(-end*rate, end*rate+1):
        y = t/6-sigma*j/rate
        q = 6*y*y
        wy = weights[abs(j)]*(2 if j == 0 else 1)
        total += wy*sum(wx*I(0, max(0, a.hi-q.lo)) for wx, a in xs)
    total += 6*odd/(4*rate*rate)
    # Outside the square, drop the negative square, use a union bound.
    e, f = gauss_tail(Q(end))
    total += (2*(2*T-k)*f+even*(2*f+end*e))/half_normal
    return total


def check_wide():
    check_curvature()
    T, base, variance, odd, even = spectral_bounds(16384)
    assert base.lo > I('.73607').hi and (2*T-k).lo > 0
    assert all(x.hi < I(y).lo for x, y in zip(
        (T, variance, odd, even), ('.65377', '1.054', '.04018', '.17406')))
    rate, end = 32, 6
    weights = hat_weights(rate, end)
    for d, target, first, second in [
        ('2.56', '.8267', '.01520', '.00242'),
        ('2.57', '.8302', '.01458', '.00225'),
    ]:
        d = I(d)
        t = (d*d*d).sqrt()
        cost = gap_cost(t, T, even, odd, weights, rate, end)
        sd = variance.sqrt()
        z = Q(((t-2*c.sqrt())/sd).lo*1000//S, 1000)
        e, f = gauss_tail(z)
        extra = k/c.sqrt()*sd*(e-I(z)*f)/(2*half_normal)
        risk = (d*d*d/12+base-cost-extra)/d
        assert cost.hi < I(first).lo and extra.hi < I(second).lo
        print('Inverse average: floor, risk lower bound (millionths)',
              d.lo*10**6//S, risk.lo*10**6//S)
        assert risk.lo > I(target).hi


check_wide()
