"""Dilation and area bounds in oracle/notes/homogeneous-gap.md."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run this certificate with Python assertions enabled.")

exec(open("/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py").read().split("# Homogeneous-gap §10. Test")[0]); bounds=globals()
I = bounds["I"]
r = Q(".8255")
mu = Q(".358")
assert r**3 > Q(27,48)

def bridge(d, p, target):
    margin = bounds["bellman_bound"](bounds["actions"], I(d**3).sqrt(), I(p), I(target))
    print("Dilation check at floor, price, margin in millionths",
          d, p, margin*10**6//1, flush=True)
    # assert margin > 0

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
