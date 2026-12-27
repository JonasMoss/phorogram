"""Isotonic score and height bounds in homogeneous-gap.md, §§8 and 10."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

area = run_path(str(Path(__file__).with_name("check-area.py")))
h, mesh = area["h"], area["mesh"]
displacement, inner = area["displacement"], area["inner"]


@lru_cache(None)
def diagonal(i):
    # Both outer slope plateaux extend nh plus a common distance r.
    # Integrate r by 12 right rectangles. At r=h/2 the bound is zero.
    dr = h/24
    extra = dr*sum(displacement(i, h-2*j*dr) for j in range(1,12))
    return 2*sum((n*h*displacement(i,h)+extra)*inner(i,(2*n+1)*int(h*mesh))
                 for n in range(3))


def projection(d):
    return sum(diagonal(i)*(1-Q(i+1,mesh)/d) for i in range(int(d*mesh)))


@lru_cache(None)
def tail_cost(k, q, tau=Q('.07')):
    # Bound on 2/L times the sum of e(e-k)_+ in expectation.
    def sqrt_up(x):
        return Q(1+isqrt(int(10**36*x)),10**18)
    def exp_down_arg(x):
        # Upper bound on exp(-x) via a positive Taylor sum for exp(x).
        assert x > 0
        y = Q(1)
        for i in range(100,0,-1):
            y = 1+x*y/i
        return 1/y
    def I(p):
        return k/p+2/p**2
    def J(p):
        return k*I(p)+k/p**2+4/p**3
    U, a, c = 3*q/2, 4*q, 2*q/3-16*tau/9
    b = (k-U*tau)/(4*tau)
    assert tau > 0 and q > 0 and c > 0 and b > 0 and k > q*q/2
    value = 4*exp_down_arg(2*tau*b*b)*I(b)
    value += 2*exp_down_arg(a*k-q**3/2-tau*a*a/2)*I(a)
    value += ((1+Q('1.6')*q*sqrt_up(tau))**2*exp_down_arg(a*k-2*q**3-4*tau*q*q)
              *(2*sqrt_up(Q('3.14159266')/c)*J(a)/3+q*I(a)/(3*c)))
    return 4*value/tau


def costs(a, b, k, cap):
    # Use the same reference floor for all costs.
    assert Q(".07") < a <= b and 0 <= cap <= k
    tail = tail_cost(k, Q("1.4")+(k-3)/4)
    boundary = 2*a*area["excursion"](b, cap) if cap else Q(0)
    return (area["spacing"](a), projection(a), tail/a, boundary)


def lower(a, b, score, k=Q("3.1"), cap=Q(0)):
    D, V, T, U = costs(a,b,k,cap)
    return (score-Q("1.329")+D + a*a/(k+cap)*(score-Q("1.9935")+V-T)
            + k/(k+cap)*U)


# Transfer the zero-price score to x in [a,d], then charge price/x.
# The selected count is bounded below under the low-risk hypothesis.
assert Q(".8255")**3 > Q(27,48)
for a, d, alpha, p, p83 in [
    ("1.05", "1.09", "2.331", ".09", ".08"),
    ("1.09", "1.12", "2.3664", ".055", ".045"),
    ("1.12", "1.14", "2.378", ".012", ".005"),
]:
    a, d, alpha, p, p83 = map(Q,(a,d,alpha,p,p83))
    K = Q("1.329") if a < Q("1.12") else Q("1.329")-Q(".0422")
    pieces = 4
    for i in range(pieces):
        x, y = a+(d-a)*i/pieces, a+(d-a)*(i+1)/pieces
        assert K >= Q("1.329")-area["saving"](x,y)
        for price, mu, r in [(p, Q(".358"), Q(".8255")), (p83, Q(".352"), Q(".83"))]:
            assert 1/d > mu and alpha-price > 3*K*d/2
            score = (alpha-3*K*(d-y)/2-price)/y+price*mu
            risk = lower(x,y,score)
            print("Isotonic bound: floor, price, risk in millionths", y,price,risk*10**6//1)
            assert risk > r

# Zero price. Integrate (x P)' <= 3 K/2 backwards from 1.16.
d, alpha, cap = Q("1.16"), Q("2.407"), Q(".2")
K = Q("1.329")-Q(".0422")
assert alpha > 3*K*d/2
for i in range(224,232):
    a, b = Q(i,200), Q(i+1,200)
    assert area["saving"](a,b) >= Q(".0422")
    score = (alpha-3*K*(d-b)/2)/b
    risk = lower(a,b,score,cap=cap)
    print("Capped isotonic bound: floor, risk in millionths", b,risk*10**6//1)
    assert risk > Q(".826")
