"""High-price comparison in oracle/notes/homogeneous-gap.md, section 10.

Reuse the exact bridge and contact-spacing bounds, including their checks.
All thresholds are rationals. The new comparison also controls the count
of the competitor uniformly over the policies in the bridge calculation.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

bounds = run_path(str(Path(__file__).with_name("check-bin-response.py")))
I = bounds["I"]
d = Q("2.78")
mu = Q(".352")
u = Q("1.32")
assert d > Q("2.57") and min(bounds["drifts"]) == -4

# EU is nondecreasing in the drift. At b=-4 its value is
# (1-4 J(4)/e(4))/2 by the unconditional time moment in section 10.
e, j = bounds["gauss_tail"](Q(4))
min_delay = (1-4*j/e)/2
assert Q(min_delay.lo, I.S) > Q(".0266")
assert d*(1+Q(".0266"))*mu > 1

# The low-risk upper bound is decreasing in the count above mu.
beta = 2-2/u**3
assert beta/(6*mu**3) < 5
upper = Q(".83")+Q("1.329")*u-beta/(12*mu**2)
assert upper < Q("1.824")
for floor, price, score in [
    ("0",    "8.35", "-3.10025"),
    ("1",    "8.32", "-3.07962"),
    ("1.5",  "8.24", "-3.02271"),
    ("1.8",  "8.16", "-2.96694"),
    ("2",    "8.08", "-2.90872"),
    ("2.2",  "7.99", "-2.84519"),
    ("2.3",  "7.94", "-2.81031"),
    ("2.5",  "7.82", "-2.72476"),
    ("2.55", "7.78", "-2.69441"),
]:
    a, p, alpha = map(Q, (floor, price, score))
    saving = u*bounds["spacing"](a/u**2)
    assert p > 5 and alpha/d > upper-mu*p-saving
    margin = bounds["bellman_bound"](bounds["actions"], I(d**3).sqrt(), I(p), I(alpha))
    assert margin > Q(".001")
    print("Price bound: floor, price, Bellman margin in millionths",
          floor, price, margin*10**6//1)
