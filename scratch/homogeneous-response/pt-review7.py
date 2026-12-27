"""Dilation and area bounds in oracle/notes/homogeneous-gap.md."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run this certificate with Python assertions enabled.")

bounds = run_path("/workspace/pt-base.py")
I = bounds["I"]
r = Q(".8255")
mu = Q(".358")
assert r**3 > Q(27,48)

def bridge(d, p, target):
    margin = bounds["bellman_bound"](bounds["actions"], I(d**3).sqrt(), I(p), I(target))
    print("Dilation check at floor, price, margin in millionths",
          d, p, margin*10**6//1, flush=True)
    assert margin > 0

# Uniform bounds at each price threshold. The same d is used for the
# small-floor bridge and the wide-floor triangular response.
assert Q(".551")**3 > Q(1, 6)
assert Q(".551") > Q("1.28") * Q(".4295")
for row in [
    ("1.6",  "0",    ".551", ".73",  "1.25", ".9"),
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
