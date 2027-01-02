"""Dilation and area bounds in oracle/notes/homogeneous-gap.md."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run this certificate with Python assertions enabled.")

bounds = run_path(str(Path(__file__).with_name("check-bin-response.py")))
I = bounds["I"]
r = Q(".8255")
mu = Q(".358")
assert r**3 > Q(27,48)

def bridge(d, p, target):
    margin = bounds["bellman_bound"](bounds["actions"], I(d**3).sqrt(), I(p), I(target))
    print("Dilation check at floor, price, margin in millionths",
          d, p, margin*10**6//1, flush=True)
    assert margin > 0

# The score bound at the price in each row extends to all higher prices.
for width, price in [
    (".94",".9"),("1","1.10"),("1.05","1.20"),("1.09","1.26"),
    ("1.2","1.31"),("1.3","1.35"),("1.7","1.37"),
    ("1.8","1.38"),("1.9","1.40"),("2","1.42"),("2.1","1.44"),
    ("2.2","1.46"),("2.3","1.49"),("2.4","1.53"),("2.5","1.56"),("2.546","1.58")]:
    d, p = map(Q,(width,price))
    assert 1/d < 3*mu
    bridge(d, p, 3*d*(r-mu*p))

# The endpoints suffice by convexity of the upper bound in price.
d = Q(".94")
a = Q(".32")
for row in [
    (".43",".380",".705","1.122","1.8241"),
    (".54",".482",".569","1.184","1.7469"),
    (".64",".589",".515","1.227","1.6638"),
    (".73",".687",".487","1.258","1.5893"),
    (".80",".769",".472","1.280","1.5267"),
    (".845",".826",".464","1.295","1.4825"),
    (".88",".866",".459","1.304","1.4529"),
    (".90",".892",".457","1.311","1.4327"),
]:
    b, p, w, u, target = map(Q,row)
    assert a < p < b and 0 < w < 1 and u > 1
    k = 3-2*w
    for price, score in [(a,target+(p-a)/2), (b,target-(b-p))]:
        assert (k*r+w*Q("1.329")*u-score/d)**3 < Q(9,16)*w*(2-2/u**3)*(price*k)**2
    bridge(d,p,target)
    a = b
assert a == Q(".9")


# Extra rows from check-half-bridge.py, using check-count.py.
def density(risk):
    return (Q("1.8988121")-risk)/Q("2.943")


mu = density(r)
assert mu == Q(".3647")
assert 1/Q("2.539") < 3*mu
assert Q("2.178") > 3*Q("2.539")*(r-Q("1.48")*mu)

# Use the same competitor at every price from .3 on, for .94 <= floor <= 1.02.
area = run_path(str(Path(__file__).with_name("check-area.py")))
d, p, target, end = map(Q, ("1.02", ".5396", "1.8893", ".838"))
assert Q(".3") < p < end and 1/d < 3*mu
assert target-(end-p) > 3*d*(r-end*mu)
for a,b,w,u,x,saving in [
    (Q(".3"), p, Q(1), Q("1.055"), Q(".84"), Q(".015")),
    (p, end, Q(".4622"), Q("1.2986"), Q(".53"), Q(".004")),
]:
    assert 0 < w <= 1 and u > 1 and Q(".94") >= x*u*u
    assert area["spacing"](x) > saving
    k = 3-2*w
    for price in (a,b):
        score = target+min((p-price)/2,p-price)
        diff = k*r+w*(Q("1.329")-saving)*u-score/d
        assert diff**3 < Q(9,16)*w*(2-2/u**3)*(price*k)**2
print("Exterior tests passed at floor 1.02 and price 1.48")

# Use check-lag.py at the first six floors and the rescaled plateau test thereafter.
ratios = {Q(price): Q(ratio) for price,ratio in [
    ("1.6",".99"), ("1.7",".98"), ("1.8",".96"), ("2",".935")
]}
assert Q(".884")*Q(".99") > Q("1.06")*r
d0 = Q("2.537")
def slope_term(width):
    t = I(width**3).sqrt()
    return I(width**3)/12-(t-I("4.1036"))*(t-I("4.1036"))/6


for width, price, target in [
    ("1.532", "0", ".58871"),
    ("1.7", ".25", ".608"),
    ("1.9", ".5", ".6512"),
    ("2.2", ".8", ".703"),
    ("2.3", "1", ".74"),
    ("2.5", "1.35", ".795"),
    ("2.568", "1.6", ".834"),
    ("2.6", "1.7", ".844"),
    ("2.654", "1.8", ".86"),
    ("2.75", "2", ".884"),
]:
    d, p, risk = map(Q, (width, price, target))
    mu = density(risk)
    assert 1/d < 3*mu
    if p == 0:
        assert 3*d*risk < Q("2.705712")
        assert risk**3 > Q(1, 6)
        # Match the zero-price row to the comparison used by the C verifier.
        oracle = run_path(str(Path(__file__).resolve().parents[1] / "constc" / "bound.py"))
        assert risk == Q(oracle["FITTED_LOWER"])
        assert risk > Q(oracle["FITTED_RATIO"]) * Q(oracle["UPPER"])
    else:
        bridge(d, p, 3*d*(risk-p*mu))

    if d >= d0:
        # In the unit-width test only the slope term and the charge K change.
        # K decreases, so the old charge still applies.
        wide = (I(d0*Q(".8256"))+slope_term(d)-slope_term(d0))/I(d)
        assert wide.lo > I(risk).hi and risk*ratios[p] > r
        print("Rescaled plateau bound in millionths", d, wide.lo*10**6//I.S)


# Ordered cuts. The coefficient of x^a y^b is in row a, column b.
q, K = Q('2'), Q('1.845')
N = 26
coef = [list(map(int, row.split())) for row in """
0 0 0 0 0 0 0 0 0 0 0 0 0
5070070 42395186 -506167492 2108535656 -4697164215 6078950749 -4415775799 1383407039 198567603 -210717955 0 14271658 0
453141545 2288096612 -6183522626 8883562417 -6348855293 1603867857 0 190065945 29492103 0 0 -181915620 103224305
-632684944 2775307344 -2163497345 -396451708 -728569052 2052151789 0 -654384563 0 0 0 -21744563 18145892
535787886 -4414336556 6414081408 0 -9431674483 9849208442 0 -1211397222 -4133058414 0 0 4004606221 -1872009252
0 2125031820 -1526117561 0 0 0 -3945727508 0 0 8037769956 0 -4328891678 0
-402807747 1165103894 -9272408774 10129667208 0 0 -5004855280 0 7727819781 394633322 0 -18438266864 12839516647
183669100 0 3471248683 0 0 0 0 0 0 0 -608425136 0 0
0 -1845654458 6315151513 -12431079278 0 0 0 0 0 -20643499740 0 45148800201 -23800475327
302000760 0 0 0 0 657371064 19436354061 0 0 0 0 0 -9887824513
-334543732 0 -157552001 0 3215139761 0 0 -20495997348 0 0 -12952504917 0 21638641830
0 2022146518 -7742707505 10931351709 3153793662 -16093261922 -6952738242 0 0 98296674219 -69700155655 -17691324986 8121622530
66337748 -1152002509 4302006401 -5402410838 -2329121520 0 22084970714 0 -34327111010 0 0 30338634614 -14466002294
""".strip().splitlines()]


def reflected():
    # Bernstein coefficient i of x^j on [0,1] at degree N.
    n = len(coef)
    assert n <= N and all(len(a)==n for a in coef)
    roots = [[Q(comb(i,j),comb(N,j)) for j in range(n)] for i in range(N+1)]
    terms = [(a,b,w) for a,row in enumerate(coef) for b,w in enumerate(row) if w]
    assert all(a>0 for a,b,w in terms)
    assert sum((a-1)*w for a,b,w in terms if b==0) >= 1
    # Check the four polynomials on the unit square.
    interior = [(a,b,w*(q*(q-1)-a*(a-1)-b*(b+1))) for a,b,w in terms]
    for x in roots:
        assert sum(x[a]*b*w for a,b,w in terms) >= 0
        edge = K*sum(x[b]*(a-1-b)*w for a,b,w in terms)
        for y in roots:
            assert sum(x[a]*y[b]*w for a,b,w in terms) >= 0
            assert sum(x[a]*y[b]*w for a,b,w in interior) >= 0
            assert edge >= sum(x[a-1]*y[b]*a*w for a,b,w in terms)


reflected()


def exp_upper(x):
    assert x > 0
    return 1/sum(x**k/factorial(k) for k in range(33))


y = Q('1.19')
log_K = Q('.61248')
assert K*exp_upper(log_K) < 1


@lru_cache(None)
def excess(tau):
    # N(0,1/4) + Gamma(2, rate 2*tau). Use the Gaussian intervals
    # from check-bin-response.py, with symmetry for negative arguments.
    def normal(z):
        f, tail = bounds['gauss_tail'](abs(z))
        mass = 2*bounds['half_normal']
        p = tail/mass
        return f/mass, p if z >= 0 else 1-p

    phi, bar = normal(2*y)
    phi2, bar2 = normal(tau-2*y)
    a = phi/2+bar*(1/tau-y)
    b = phi2/2+bar2*(y-tau/2+1/tau)
    assert b.lo > 0
    value = a+b*exp_upper(2*tau*y-tau*tau/2)
    return Q(value.hi, I.S)


def ramp(theta):
    return theta/24+log_K/theta


def rate_over_theta(theta):
    return theta*q*(q-1)/2


# Score per length from (8) at the right endpoint applies throughout
# each interval. Only retain actions that also work at positive prices.
slack = Q('.038')
actions = [[a for a in row if a[4].lo*(1-slack) >= I.S]
           for row in bounds['actions']]
assert all(actions)
theta = Q('2.73')


def required_score(a, b):
    # Bound P(d,price) plus price times the bin density for a <= d <= b.
    tau = min(Q('4.7'), 1+Q(I(a**3).sqrt().lo*200//I.S, 200))
    tail = excess(tau)
    upper = Q(I(b).sqrt().hi, I.S)
    return max(r+2*upper*((1-e)*ramp(theta)+e*(rate_over_theta(theta)+y)+tail)
               +3*e/(8*a)-a*a*(1+2*e)/6 for e in (0,slack))


left = 1020
for right in (1219, 1418, 1510, 1595, 1640, 1683, 1740, 1783, 1819,
              1850, 1878, 1905, 1931, 1957, 1984, 2013, 2043, 2077,
              2115, 2158, 2209, 2268, 2339, 2426, 2480, 2537):
    assert right > left
    d = Q(right,1000)
    target = d*max(required_score(Q(i,1000), Q(i+1,1000)) for i in range(left,right))
    margin = bounds["bellman_bound"](actions, I(d**3).sqrt(), I(0), I(target))
    print("Spare length check at floor, margin in millionths",
          d, margin*10**6//1, flush=True)
    assert margin > 0
    left = right
assert left == 2537


# At floor 1.9 use both half-window scores from check-half-bridge.py.
d = Q('1.9')
lo, hi = Q('2.61896'), Q('2.61897')
assert lo**2 < d**3 < hi**2
tail = excess(lo+1)
assert tail < Q('.010895')
for theta, constant, slope in [
    ('2.6', '.7153', '16.14'),
    ('2.0', '.9545', '12.758'),
]:
    theta, constant, slope = map(Q,(theta, constant, slope))
    assert 2*hi*(ramp(theta)+tail)-d**3/6 < constant
    assert 2*hi*(rate_over_theta(theta)+y+tail)+Q(3,8)-d**3/2 < constant+slope
    print("Ordered cuts at floor 1.9", constant, slope)


def limit(e):
    return d*r+Q('.7153')+Q('16.14')*e


assert limit(Q('.046')) < Q('3.027')
e = Q('.045')
for a,b,p,score in [('0','.12','0','3.027'), ('.12','.9','.2','2.868')]:
    a,b,p,score = map(Q,(a,b,p,score))
    for price in (a,b):
        assert limit(e) < score+min((p-price)/2,p-price)+(1-e)*price
# From .9 on the upper bound from (9) falls faster than the score.
price = Q('.9')
assert 3*(1-e)>1 and 3*(d*r-price*(1-e)) < Q('2.868')+Q('.2')-price
