"""Isotonic score and height bounds in homogeneous-gap.md, §§8 and 10."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

area = run_path('/workspace/phorogram/oracle/sim/homogeneous/check-area.py')
h, mesh = area["h"], area["mesh"]
S, PI, PI_UP = area["S"], area["PI"], area["PI_UP"]
root, expneg, survival = area["root"], area["expneg"], area["survival"]
H, extent, step = int(h*mesh), 5*mesh, 4
assert H == h*mesh and mesh == 32*step


@lru_cache(None)
def margin(i):
    # Integral of z^(-1/2) times a lower bound on the factors independent of x.
    a, b = Q(i,mesh), Q(i+1,mesh)
    dz = 2*(root(b)-root(a)-1)
    assert dz > 0
    pref = dz*root(h*h/(2*PI_UP))//S
    mean = root(PI*a/8) if b<h else root(PI_UP*b/8)+1
    loss = (b-h)*Q(mean,S)+b*max((a-h)**2,(b-h)**2)/24+b*h*h/12
    return pref*expneg(loss)//S


@lru_cache(None)
def kernel(j):
    # x in [j,j+1]/mesh and z in [i,i+1]/mesh.
    # Apply expneg to z(x+(z-h)/2)^2/2 at its upper bound.
    row = []
    for i in range(extent):
        m = max(abs(2*j+i-H),abs(2*j+i-H+3))
        num = (i+1)*m*m
        f = S+(-num*S//(8*mesh**3*2**24))
        assert f > 0
        for _ in range(24):
            f = f*f//S
        row.append(margin(i)*f//S)
    return row


@lru_cache(None)
def transition(j):
    return [x*survival(2*(i-H+j))//S for i,x in enumerate(kernel(j))]


@lru_cache(None)
def projected(j):
    # Sum over positive plateau lengths r/mesh up to 1.
    row = [0]*(2*mesh)
    for r in range(step,mesh+1,step):
        for i,x in enumerate(kernel(j-r)[:2*mesh]):
            row[i] += x*survival(2*(i-H+j-2*r))//S
    return row


@lru_cache(None)
def directed(d):
    assert 0 < d < 2
    # Enclose w(z)=z(d-z)_+ on each cell.
    def weight(i):
        z = Q(i,mesh)
        return max(0,z*(d-z))
    def upper(i):
        if 2*i <= d*mesh <= 2*(i+1):
            return d*d/4
        return max(weight(i),weight(i+1))
    W = 10**12
    lo = [int(W*min(weight(i),weight(i+1))) for i in range(int(d*mesh))]
    up = [int(W*upper(i))+1 for i in range(extent)]
    order = sorted(range(extent),key=up.__getitem__)
    seq = sorted((v,i) for i,v in enumerate(lo))
    total = proj = 0
    for j in range(-3*mesh,3*mesh):
        right, layers = transition(j), projected(j)
        left = transition(-j-1)
        # The atom at zero and then all left cells with upper cost below v.
        mass = survival(-2*(H+j+1))
        bill = t = 0
        for v,i in seq:
            while t < extent and up[order[t]] < v:
                u = order[t]
                mass += left[u]
                bill += left[u]*up[u]
                t += 1
            total += right[i]*(mass*v-bill)
            proj += layers[i]*(mass*v-bill)
    scale = 2*mesh*W*S**2
    return Q(total,scale), Q(2*step*proj,mesh*scale)/d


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
    return (*directed(a), tail/a, boundary)


def lower(a, b, score, k=Q("3.1"), cap=Q(0)):
    D, V, T, U = costs(a,b,k,cap)
    return (score-Q("1.329")+D + a*a/(k+cap)*(score-Q("1.9935")+V-T)
            + k/(k+cap)*U)


# Transfer the zero-price score to x in [a,d], then charge price/x.
# The selected count is bounded below under the low-risk hypothesis.
assert Q(".8255")**3 > Q(27,48)
for a, d, alpha, p, p83 in [
    ("1.05", "1.09", "2.331", ".105", ".095"),
    ("1.09", "1.12", "2.3664", ".07", ".065"),
    ("1.12", "1.14", "2.378", ".03", ".025"),
    ("1.14", "1.16", "2.407", ".016", ".01"),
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

# Zero price. Integrate (x P)' <= 3 K/2 backwards from 1.17.
d, alpha, cap = Q("1.17"), Q("2.415"), Q(".15")
K = Q("1.329")-Q(".0422")
assert alpha > 3*K*d/2
for i in range(464,468):
    a, b = Q(i,400), Q(i+1,400)
    assert area["saving"](a,b) >= Q(".0422")
    score = (alpha-3*K*(d-b)/2)/b
    risk = lower(a,b,score,cap=cap)
    print("Capped isotonic bound: floor, risk in millionths", b,risk*10**6//1)
    assert risk > Q(".826")
