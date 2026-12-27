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


# Uniform bounds at each price threshold. The same d is used for the
# small-floor bridge and the wide-floor triangular response.
assert Q(".5633")**3 > Q(1, 6)
assert Q(".5633") > Q("1.31") * Q(".4295")
for row in [
    ("1.645","0",    ".5633", ".77",  "1.216", ".92"),
    ("1.8",  ".25",  ".595", ".82",  "1.15", "1.12"),
    ("2",    ".5",   ".64",  ".87",  "1.09", "1.39"),
    ("2.2",  ".8",   ".695", ".92",  "1.04", "1.7"),
    ("2.35", "1",    ".73",  ".95",  "1.02", "1.96"),
    ("2.5",  "1.35", ".785", ".975", "1.01", "2.28"),
    ("2.76", "2",    ".87",  "1",    "1",    "2.8"),
]:
    d, p, risk, a, b, z = map(Q, row)
    density = (Q("1.96394") - risk) / Q("3.18")
    assert 1/d < 3*density
    if p == 0:
        # This row uses the signed bridge in check-signed-bridge.py.
        assert d == Q("1.645") and 3*d*risk < Q("2.7800")
    else:
        bridge(d, p, 3*d*(risk-p*density))

    assert 0 < a <= 1 and b > 0 and z > 0 and d*d < 12*risk
    constant = d*d*(2*b-b*b)/12 + 2*a*(2-a)/(3*d)
    slope = d*d*(b+b*b)/12 - 4*a/(3*d)
    sigma = I(d/40).sqrt()*a*b
    e, f = bounds["gauss_tail"](z)
    tail = sigma*(e-I(z)*f)/(2*bounds["half_normal"])
    linear = I(slope)-sigma*z
    penalty = I(3)*linear*linear*(I(12*risk).sqrt()-d)/(8*a)
    lower = I(constant)-tail-penalty
    print("Uniform bound: price, target, ramp lower bound in millionths",
          p, risk, lower.lo*10**6//I.S, flush=True)
    assert lower.lo > I(risk).hi
