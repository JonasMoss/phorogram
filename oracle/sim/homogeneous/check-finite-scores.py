"""Finite rounded cell law and truncation bounds. See knot-noise.md."""
from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
pressure = run_path(str(HERE / "check-local-pressure.py"))
H = pressure["H"]
UNIT, MASS = 1 << 28, 1 << 42
ERROR = F(1, 10**7)
SCALE = 10**54


def root(x):
    assert x >= 0
    a = isqrt(int(x*SCALE**2))
    return F(a, SCALE), F(a+1, SCALE)


def primitives(x):
    """Intervals for primitives of the half-normal and Rayleigh CDFs."""
    assert 0 <= x <= 6
    low = high = SCALE
    a = b = c = d = 0
    for j in range(160):
        u, v = (-high, -low) if j % 2 else (low, high)
        a += u
        b += v
        c += u//(2*j+1)
        d -= (-v)//(2*j+1)
        low = low*x.numerator**2//(2*(j+1)*x.denominator**2)
        high = -((-high*x.numerator**2)//(2*(j+1)*x.denominator**2))
    # First omitted terms positive, subsequent terms decrease in magnitude.
    e, f = F(a, SCALE), F(b+high, SCALE)
    u, v = x*c/SCALE, x*(d+high)/SCALE
    pi = F("3.1415926535897932384626433832795028841971")
    s, t = root(2/(pi+F(1, 10**40)))[0], root(2/pi)[1]
    assert 0 < e <= f and 0 <= u <= v
    return s*(x*u+e), t*(x*v+f), x-v, x-u


@cache
def tables(g):
    """Number of outcomes <= i/g for each magnitude on a grid of MASS."""
    assert g in (16, 128)
    z, v = [], []
    a, b, c, d = primitives(F(0))
    for j in range(1, 6*g+1):
        p, q, r, s = primitives(F(j, g))
        for table, low, high in ((z, p-b, q-a), (v, r-d, s-c)):
            n = int(MASS*g*low)
            assert (table[-1] if table else 0) < n < MASS
            assert n <= MASS*g*low <= MASS*g*high < n+1
            table.append(n)
        a, b, c, d = p, q, r, s
    for table in (z, v):
        table.append(MASS)
    return z, v


def cubic_costs():
    lo, hi = root(H**3)
    for p in range(16, 33):
        n = int(UNIT*lo*p**3/6)
        assert n <= UNIT*lo*p**3/6 <= UNIT*hi*p**3/6 < n+1
        yield n


def chord(g):
    return 32*root(H**3)[1]*F("1.41")/(8*g*g)


def exp_lower(x):
    assert x >= 0
    a = y = F(1)
    for j in range(1, 81):
        a *= x/j
        y += a
    return y


def check_lattice():
    t = root(H**3)[1]
    assert 2/F("3.14159") < F("0.8")**2
    assert F(".61")**2*exp_lower(F(1)) > 1
    assert 32*t*(F("0.8")/36+F(1, 6))/exp_lower(F(18)) < ERROR
    assert 32*t*(F(12, MASS)+F(2, UNIT))+t/UNIT < ERROR
    assert 1826*ERROR+945*chord(128) < F(".0135")
    assert (ERROR+chord(16))/H < F(".0076")
    assert ERROR/H < F(".000001")
    for g in (16, 128):
        tables(g)
    assert len(list(cubic_costs())) == 17


def check_cap():
    qs = range(16, 33)
    t = root(H**3)[1]
    A, C = pressure["cubic"], pressure["variance_half"]
    coeff = pressure["coefficients"](H**3, True)
    moment = pressure["moment"]
    # e < 11/4, all unrounded exponents on the clipped grid are < 12.
    assert 32*t*root(F(72))[1] < 12
    tiny = F(1, 10**6)
    assert 32*t*(F(12, MASS)*F(11, 4)**12+F(2, UNIT))+t/UNIT < tiny
    assert 32*t*F(1, 16)*root(F(1, 2))[1]+(32*t)**2/1024+tiny < F(".061")
    assert C(32)/1024+32*tiny < F(".010")
    # Weight of each path with a fictitious incoming duration 16.
    w = {p: F("1.046")**(p-16) for p in qs}
    rate = F("1.60")*H
    loss = F(".075")
    peak = F(0)
    for p in qs:
        assert moment(coeff, p, 0) < exp_lower(F("3.5")-loss)
        row = sum(moment(coeff, p, q)*w[q] /
                  exp_lower(rate*q+A(q)-C(q)-loss) for q in qs)
        peak = max(peak, row/w[p])
    assert peak < F(".943")
    print("Path matrix, maximum weighted row in millionths", (peak*10**6).__ceil__())

    def negative(span):
        n = span//16
        p, m = divmod(span, n)
        return sum(A(q)+C(q)+F(".010") for q in [p]*(n-m)+[p+1]*m)

    for k, clip in [(64, F(9)), (512, F("2.45"))]:
        for j in range(k+16, k+48):
            assert negative(j-k) < 18
            assert negative(j) < rate*j
            assert rate*(j-k)+F("3.5") < F("21.5")
        exponent = (k*H*clip-rate*(k+47)-F("21.5"))/2
        tail = 64/(k*H*exp_lower(exponent))
        assert tail < F(".00003")
        print(k, "upper cap cost in millionths", (tail*10**6).__ceil__())


if __name__ == "__main__":
    check_lattice()
    check_cap()
