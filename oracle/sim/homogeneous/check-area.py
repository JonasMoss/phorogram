"""Rational lower bounds on two corrections to the convex minorant area."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run this certificate with Python assertions enabled.")

# The integration mesh is 1/128. Round down in units of 1/S or finer.
S = 10**18
PI = Q('3.14159265')
PI_UP = Q('3.14159266')


def root(x, scale=S):
    return isqrt(int(scale**2*x))


def expneg(x, scale=S):
    # Lower bound for exp(-x), allowing x<0.
    n = 24
    a = scale + (-scale*x//2**n)
    assert a > 0
    for _ in range(n):
        a = a*a//scale
    return a


@lru_cache(None)
def moments(q, n):
    # I_m(q) for even m=0,2,...,4n. Degree 15 minorant for exp(-x/4).
    h = 10**50
    vals = [Q(root(PI/q, h), 2*h), Q(1, 2*q)]
    for i in range(4*n+14):
        vals.append(vals[i]*(i+1)/(2*q))
    lower = []
    for i in range(0, 4*n+1, 2):
        x = sum(vals[i+j]*Q((-1)**j, 4**j*factorial(j)) for j in range(16))
        lower.append(max(0,x))
    return lower


# Multi-tangent survival with step 1/4.
# Integrate products of 2 sinh, dropping positive terms of degree >= 2*n.

@lru_cache(None)
def survival_poly(k=16, n=60):
    A = 10**230
    he = Q(root(1/PI_UP), S)
    const = Q(root(2/PI_UP), S)
    z = [int(A*32*he*m) for m in moments(6,n)[1:n+1]]
    w = [int(A*2*const*4**j/factorial(j)) for j in range(1,2*n,2)]
    for q in [4]*(k-2)+[2]:
        u = [int(A*m) for m in moments(q,n)]
        old = [x*y//A for x,y in zip(z,w)]
        z = [sum(m*u[i+j+1] for j,m in enumerate(old))//A for i in range(n)]
    return [2*m//factorial(2*i+1) for i,m in enumerate(z)], A, k

mesh = 128


@lru_cache(None)
def survival(i):
    x = Q(i,2*mesh)
    poly, A, k = survival_poly(min(16,max(2,round(7-3*x))))
    v = x+Q(k,4)
    if v <= 0:
        return 0
    r = 0
    a, b = v.numerator**2, v.denominator**2
    for c in reversed(poly):
        r = c+r*a//b
    loss = (x*x/2+sum((x+Q(j,4))**2 for j in range(1,k)))/8
    value = r*v.numerator//v.denominator
    return max(2*x*S//1, value*expneg(loss,A)*S//A**2)

h = Q(3,4)
assert h*mesh == int(h*mesh)


@lru_cache(None)
def inner(i, shift):
    # Integrate in x over [0,3], taking lower endpoints in each j.
    # The other half is accounted for in the prefactor.
    step = expneg(Q(i+1,2*mesh**3))
    factor = S
    next_factor = step
    grow = step*step//S
    total = 0
    for j in range(3*mesh):
        factor = factor*next_factor//S
        next_factor = next_factor*grow//S
        total += survival(i-shift-2*j-2)*survival(i-shift+2*j)*factor
    return Q(total//(S*S*mesh),S)


@lru_cache(None)
def displacement(i, step):
    a, b = Q(i,mesh), Q(i+1,mesh)
    area = (root(PI*a/8) if b<step else root(PI_UP*b/8)+1)
    loss = (b-step)*Q(area,S)+b*max((a-step)**2,(b-step)**2)/24+b*step*step/12
    return step*Q(root(a/(2*PI_UP)),S)*Q(expneg(loss),S)/(2*mesh)


@lru_cache(None)
def pair(i):
    contacts = sum(inner(i,(2*n+1)*int(h*mesh)) for n in range(3))
    return displacement(i, h)*contacts


def spacing(d):
    return sum(pair(i)*(d-Q(i+1,mesh)) for i in range(int(d*mesh)))


@lru_cache(None)
def edge(i):
    a, b = Q(i,mesh), Q(i+1,mesh)
    loss = b**3/24 + b*Q(root(PI_UP*b/8)+1,S)
    return Q(root(1/(2*PI_UP*b)),S)*Q(expneg(loss),S)*inner(i,0)/mesh


def excursion(d, cap=None):
    area = Q(0)
    for i in range(int(2*d*mesh)+1, 5*mesh):
        a, b = Q(i,mesh), Q(i+1,mesh)
        u = a/2-d
        w = b/2-d
        q = (b-u)*Q(root(w/2)+1,S) + 4*Q(root((1-u/b)/PI)+1,S)
        mills = q*(q*q+5)/(q**4+6*q*q+3)
        if cap is not None:
            # Truncate the standardised integral at a lower bound on its limit.
            assert cap > 0
            t = cap*S/(root(w/2)+1)
            x = q*t+t*t/2
            den = 1
            for j in range(12,0,-1):
                den = 1+x*den/j
            mills = Q(max(0, (mills-1/(den*(q+t)))*S//1),S)
        area += edge(i)*Q(root(u/2),S)*mills
    return area


def saving(a, b):
    assert 0 < a <= b
    return spacing(a) + 2*a*excursion(b)


for row in [
    ('1.08', '1.09', '.0406'), ('1.09', '1.10', '.0412'), ('1.10', '1.11', '.0417'),
    ('1.11', '1.12', '.0422'), ('1.12', '1.13', '.0427'),
    ('1.13', '1.14', '.0433'), ('1.14', '1.15', '.0439'),
    ('1.15', '1.16', '.0445'), ('1.16', '1.18', '.0448'),
    ('1.18', '1.20', '.0462'), ('1.20', '1.25', '.0468'),
    ('1.25', '1.30', '.0511'),
]:
    a, b, target = map(Q, row)
    gain = saving(a, b)
    print("Both area costs: floor range and gain in millionths", a, b, gain*10**6//1)
    assert gain > target
