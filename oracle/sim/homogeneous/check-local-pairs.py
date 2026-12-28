"""Outward Brownian maxima and last passages for paired points at d=1.9.

Run with assertions enabled. See 'Pairing points one bin apart' in knot-noise.md.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

d = F(19, 10)
A = d**3 / 12
S = 10**12
N = 600
M = 4*N


def ceildiv(a, b):
    return -((-a)//b)


def root(x, upper=False):
    n = isqrt(x.numerator*S*S//x.denominator)
    return F(n+upper, S)


def layer(i, upper):
    x = F(i, N)
    return x*x if x*x <= A else 2*root(A, upper)*x-A


def horizon(i):
    """Upper bound on an admissible horizon, in units 1/S."""
    x = F(i, N)
    v = layer(i, True)
    limit = min(F(2), root(1+2*v/A, True))
    best = limit
    for h in range(69, 98, 4):
        t = 1+F(h, 100)*(limit-1)
        z = t*t-1
        if A*t*t <= v or A*z >= 2*v:
            continue
        f2 = (2+z)*(2*v-A*z)
        num = 2*t*(A*t*t-v)
        # b=t-(k(v)-f)/c, c=num/f. Use k(v) >= 2x.
        b = t+(f2-2*x*root(f2))/num
        assert b >= 1
        best = min(best, b+f2/(2*num*num))
    return ceildiv(best.numerator*S, best.denominator)


def phi_table():
    # Enclose exp(-y) between powers of (1-y/n) and 1/(1+y/n).
    a, b = 398942280401, 398942280402
    assert 2*F("3.141592653590")*a*a < S*S < 2*F("3.141592653589")*b*b
    lo, hi = [], []
    unit = S*S
    den = M*M*2**43
    for j in range(8*M+1):
        v = unit-ceildiv(unit*j*j, den)
        w = ceildiv(unit*den, den+j*j)
        assert 0 < v <= w
        for _ in range(42):
            v = v*v//unit
            w = ceildiv(w*w, unit)
        lo.append(a*v//unit)
        hi.append(ceildiv(b*min(w, unit), unit))
    return lo, hi


def primitive(phi, upper):
    # Integral from zero. Trapezoid error <= x/(24 M^2) since |phi''| <= 1/2.
    total = [0]
    running = 0
    for i in range(1, len(phi)):
        running += phi[i]+phi[i-1]
        if upper:
            total.append(ceildiv(running*12*M+i*S, 24*M*M))
        else:
            total.append((running*12*M-i*S)//(24*M*M))
    return total


def moments(i, lo, hi, cdf, tail):
    # Lower bounds on I_j(z) on [(i-1)/N,i/N], using I_j(z)/z decreasing.
    k = 4*i
    a, b = 2*tail[k], S-2*cdf[k]
    vals = [a]
    for j in range(1, 6):
        den = N*N*(2*j-1)
        a, b = max(0, (2*i*N*lo[k]-i*i*b)//den), ceildiv(2*i*N*hi[k]-i*i*a, den)
        assert a <= b
        vals.append(a*(i-1)//i)
    return vals


def check():
    lo, hi = phi_table()
    cdf = primitive(lo, False)
    cdf_hi = primitive(hi, True)
    tail = [max(0, S//2-v) for v in cdf_hi]
    assert tail[-1] == 0
    table = [moments(k, lo, hi, cdf, tail) for k in range(1, 3*N+1)]
    weights = [cdf[j]*lo[j+1] for j in range(3*M)]
    main = added = 0
    for i in range(1, 2*N+1):
        L = horizon(i)
        slope = isqrt(2*L*S)+1
        # First event. Truncate the y integral at 3 and the tail at 8.
        p = 16*sum(w*tail[min(8*M, 8*i+ceildiv(slope*j, S))]
                   for j, w in enumerate(weights, 1))//(M*S*S)
        q = 0
        for k, vals in enumerate(table, 1):
            # u/M = 2x_right+z_right, v/M subtracts 3 times the h cutoff.
            u = 8*i+4*k
            v = u-min(12*(i-1), 6*(k-1))
            a = 12*(k-1)-2*u
            mass = cdf[u]-cdf_hi[v] if a >= 0 else cdf_hi[u]-cdf[v]
            h = max(0, (a*mass+2*M*(lo[v]-hi[u]))//(9*M))
            y = 0
            for f in reversed(vals):
                y = f+y*S//(2*L)
            q += h*(y*S//L)
        q = q*4*113//(355*N*S)
        dv = int(layer(i, False)*S)-int(layer(i-1, True)*S)-1
        assert dv > 0 and p+q <= S
        main += dv*p
        added += dv*q
        if i == 17*N//10:
            # The point pair centred in the window gives d(Q-b) >= v/2.
            cost = (A+layer(i, False)/2)/d
            assert cost**3 > F(27, 48) and p+q > 33*S//10**6
            print("At the equal-bin target, probability in millionths, down", (p+q)*10**6//S)
    bound = (A+F(main+added, S*S))/d
    assert bound > F(320387, 10**6)
    print("First event alone, millionths, down", (A+F(main, S*S))/d*10**6//1)
    print("With last passages, millionths, down", bound*10**6//1)


if __name__ == "__main__":
    check()
