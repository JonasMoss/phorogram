"""Dilation and area bounds in oracle/notes/homogeneous-gap.md."""
from fractions import Fraction as Q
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
assert Q(".587")**3 > Q(1, 6)
assert Q(".587") > Q("2.35") * Q(".248869")
ratios = {Q(price): Q(ratio) for price,ratio in [
    ("1.6",".99"), ("1.7",".98"), ("1.8",".96"), ("2",".935")
]}
assert Q(".884")*Q(".99") > Q("1.06")*r
d0 = Q("2.537")
def slope_term(width):
    t = I(width**3).sqrt()
    return I(width**3)/12-(t-I("4.1036"))*(t-I("4.1036"))/6


for width, price, target in [
    ("1.539", "0", ".587"),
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
        assert 3*d*risk < Q("2.7102")
    else:
        bridge(d, p, 3*d*(risk-p*mu))

    if d >= d0:
        # In the unit-width test only the slope term and the charge K change.
        # K decreases, so the old charge still applies.
        wide = (I(d0*Q(".8256"))+slope_term(d)-slope_term(d0))/I(d)
        assert wide.lo > I(risk).hi and risk*ratios[p] > r
        print("Rescaled plateau bound in millionths", d, wide.lo*10**6//I.S)


# Ordered cuts and little spare length at floor 1.9.
d, score = Q('1.9'), Q('2.914')
bridge(d, Q(0), score)
lo, hi = Q('2.61896'), Q('2.61897')
assert lo**2 < d**3 < hi**2


def exp_upper(x):
    assert x > 0
    v = Q(1)
    for j in range(32, 0, -1):
        v = 1 + v*x/j
    return 1/v


# E[(N(0,1/4)+Gamma(2,2t)-1.5)_+] at t=d^(3/2).
y = Q('1.5')
normal_density = Q('.399')
assert 2*Q('3.14159')*normal_density**2 > 1
u = 3-lo
a = normal_density*exp_upper(Q(9, 2))*(Q(1, 2)-(y-1/lo)*Q(3, 10))
b = (y-lo/2+1/lo)*(Q(1, 2)+normal_density*u)
b += normal_density*(1-(3-hi)**2/2+u**4/8)/2
tail = a + exp_upper(3*lo-d**3/2)*b
assert tail < Q('.0075')

for theta, beta, z, constant, slope in [
    ('2.75', '9.7', '.3123', '.668', '22.29'),
    ('3.1', '7.75', '.3938', '.872', '16.71'),
]:
    theta, beta, z, constant, slope = map(Q, (theta, beta, z, constant, slope))
    assert 0 < z < 1 and 8*beta*z*z > theta**2
    upper = theta/24 + 2*(z-z**3/6+3*z**5/40)/theta
    # Affine in e. Test the endpoints e=0 and e=1.
    assert 2*hi*(upper+tail)-d**3/6 < constant
    assert 2*hi*(beta/theta+y+tail)-d**3/2 < constant+slope
    print("Ordered cuts at floor 1.9", constant, slope)

for price, slack in [(0, Q('.030')), (Q('1.5'), Q('.028'))]:
    assert d*Q('.8255')+Q('.668')+(Q('22.29')+price)*slack < score
