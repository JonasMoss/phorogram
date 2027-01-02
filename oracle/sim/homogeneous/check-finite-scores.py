"""Finite rounded cell law and truncation bounds. See knot-noise.md."""
from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt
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


def primitives(x, cdf=False):
    """Intervals for primitives of the half-normal and Rayleigh CDFs."""
    assert 0 <= x <= 7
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
    if cdf:
        # CDF interval and upper density at this point.
        return (s*u, t*v, t*f), (1-f, 1-e, x*f)
    return s*(x*u+e), t*(x*v+f), x-v, x-u


@cache
def tables(g):
    """Number of outcomes <= i/g for each magnitude on a grid of MASS."""
    assert g in (16, 128, 512)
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


@cache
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
    assert (ERROR+chord(128))/H < F(".00012")
    assert 1826*ERROR+945*chord(512) < F(".0011")
    assert 945*32*(2*ERROR+chord(512)) < F(".033")
    assert ERROR/H < F(".000001")
    for g in (16, 128, 512):
        tables(g)
    assert len(list(cubic_costs())) == 17


def check_rounded_bridge():
    t, d = F("2.7"), F(1, 16)
    phi, tau = F(".010422"), F(".04092")
    assert tau**2 < H**3
    assert 2*F("3.14159")*(phi*exp_lower(t**2/2))**2 > 1
    a = (3+(3-t*t)/(1+t*t))*phi+((1+t*t)*d*d/4+F(72, MASS))/(2*t)
    k = t-1/t+16*a
    eta = F(1, MASS)+1/exp_lower(F(18))
    assert k/(16*tau) < F("4.24")
    assert k*(d+F(2, UNIT))+16*eta < F(".174")
    x = F(".032")
    assert F("6.624")+x*(F("4.24")*x+F(".174"))**2+64*ERROR < F("6.6272")


def check_strip():
    assert 4*H**3*1092*415 < F("55.2")**2
    assert F("2.51")**2 > 2*F(22, 7)
    for a, q, c in [(F("2.1"), F(1, 60), F("2.4")),
                    (F("2.95"), F(".0014"), F("3.2"))]:
        u = a*a/2
        e = sum(u**i/factorial(i) for i in range(20))+2*u**20/factorial(20)
        assert u < 10 and a/((1+a*a)*e*F("2.51")) > q
        assert a*(a*a+3)/(a*a+2) > c
    assert F("6.624")+F(23, 2*60**2) < F("6.6272")
    assert F("6.581")+F(23, 500) < F("6.6272")
    error = F(69, 8)*F(".0014")**2
    assert error == F(".000016905")
    assert 64*H*F(".834837")-error > F("6.344744")
    assert 64*H*F(".845970")+error < F("6.429389")
    assert error/(64*H) < F(".00000223")
    assert F(".0014") < F(".98433")**416


def check_rate():
    a, t, u = F(".3"), 7*H, 7*H/8
    for m in range(1, 17):
        cost = m*(16+m)*(32+m)*H**2/6
        assert cost > F("1.3")*m
        assert cost > F("1.3")*m-F(".4")+a*m
        if m % 8 == 0:
            assert cost > 32*a+2*a*m
    lo, hi = F("3.14159"), F(22, 7)
    assert F("3.41")**2*9*H**3*t**3*hi**2 < 1
    # Lower bounds for J_k squared. Odd entries are exact.
    j = [lo*u/2, u*u]
    for k in range(2, 6):
        j.append((k-1)**2*u*u*j[k-2])
    low = [F(".01308"), F(".02159"), F(".04197")]
    for k, v in zip((4, 3, 2), low):
        assert j[k] > v*v
        assert j[k+1]*(hi/lo if k % 2 else 1) < F(".686")**2*j[k]
    assert F("3.41")*low[0] > F(".0446")
    assert 2*low[1] > F("3.3")*low[0]
    assert 6*low[1] > F("9.72")*low[0]
    assert 6*low[2] > 7*F("2.72")*low[0]

    def log1p(x):
        y = x/(2+x)
        assert 0 < y < 1
        return 2*sum(y**i/i for i in range(1, 33, 2))

    def integral(x):
        return ((1+x)**2*log1p(x)-x-3*x*x/2)/(2*x*x)

    gain = log1p(F(".0446")*a/F(".564")**8-1)
    gain += sum(integral(c*a) for c in (F("3.3"), 7, F("2.72")))
    assert gain > (F(".686")*a/3+a*a/6)*(1/H+1/(2*t))


def check_labels():
    """Contraction after the relaxed common-cut scan."""
    def upper_exp(x):
        assert 0 <= x <= 1
        return sum(x**k/factorial(k) for k in range(12))+2*x**12/factorial(12)

    h = H
    d = F(17, 20)
    gamma = 20*h
    tau = F("0.04092")
    assert tau**2 < h**3
    # Tilted second moment and the uniform martingale moment bounds.
    w = F("2.136")
    assert 3+6*d*d+d**4 < w*w*(1+d*d)
    k = 2*upper_exp(d*d)*(1+d*d)*w/(w+d)
    sigma = F("2.85")
    assert 3+k < sigma**2
    assert 4+3*k+2*upper_exp(d*d)**3*(1+4*d*d) < 88
    assert F("3.141")*F(".798")**2 > 2
    assert F("3.141")*F("2.7") > 8
    # Smooth by adding 625 centred normal summands.
    n = 550**2
    assert n+625 <= 551**2
    assert n+625 < 624*F("2.7")**7
    assert (88+F("1.596")*sigma**3)*7 < 9*12*sigma**2
    u = 551*sigma
    z = 32*tau*d
    q = F("0.402")
    assert u*F(".798")*(gamma+F(9,8)*z)+9*(gamma+z) < q*(tau*d*(n-31)+u*z/2)
    p = F("0.0000093")
    rate = F("0.0000016")
    assert q*upper_exp(rate*(n+95))*p < p-2*rate
    assert F("19.6")*upper_exp(rate*(n+95)) < 32
    assert 32 < F(".0032")*exp_lower(rate*(5760000-47))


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


def negative_moment(n):
    """Log bound by averaging sixteen paths before exponentiation."""
    f, a = [0]*(n+1), [0]*(n+1)
    costs = 0
    for start in range(16, 32):
        path = [0, *range(start, n-15, 16), n]
        for u, v in zip(path, path[1:]):
            p = v-u
            assert 16 <= p <= 31
            costs += p**3
            a[u] += p
            a[v] += p
            f[u] += p
            f[v] -= p
            for j in range(1, p):
                f[u+j] += 2*(p-2*j)
    assert sum(a) == 32*n and max(map(abs, f)) <= 32*32
    # For R before integer rounding, E R > 1.59 and E R^2 < 3.02.
    assert 2*root(2/F("3.14160"))[0]-ERROR > F("1.59")
    assert 3+F(1, 2*16**2)+F(72, MASS) < F("3.02")
    linear = H**3*sum(i*i for i in f)*(1+F(1, 1024))/(2*32**2)
    radial = -F("1.59")*root(H**3)[0]*n+F("1.51")*H**3*sum(i*i for i in a)/32**2
    return H**3*costs/96+linear+radial+F(n+1, 10**6)


def check_negative():
    for k, clip in ((64, F("6.5")), (512, F("0.82"))):
        for j in range(k+16, k+48):
            upper = negative_moment(j)+F("1.60")*H*(j-k)+F("3.5")
            t = F(int((k*H*clip-upper)*500000), 10**6)
            assert t > 0 and 64/(k*H*exp_lower(t)) < F(".00003")


if __name__ == "__main__":
    check_lattice()
    check_strip()
    check_rate()
    check_labels()
    check_rounded_bridge()
    check_cap()
    check_negative()
