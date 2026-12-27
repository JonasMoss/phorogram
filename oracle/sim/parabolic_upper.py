"""Rational certificate for the Brownian competitor in parabolic-excursions.md §4."""
from bisect import bisect_left
from fractions import Fraction as F
from math import factorial, isqrt

T = F(25, 4)
H = F(125, 8)
assert H**2 == T**3
S = 10**85  # polynomial coefficients and integral weights stored in units 1/S


def atan_bounds(q):
    # arctan(1/q) by alternating series
    partial = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(80))
    return partial, partial + F(1, 161*q**161)


l5, h5 = atan_bounds(5)
l239, h239 = atan_bounds(239)
assert F('3.141592653589') < 16*l5-4*h239 < 16*h5-4*l239 < F('3.141592653590')
PI_LO = F((16*l5-4*h239)*S**2 // 1, S**2)
PI_HI = F(-((4*l239-16*h5)*S**2 // 1), S**2)


def down(x):
    return F(isqrt(x.numerator*S**4 // x.denominator), S**2)


def up(x):
    return down(x) + F(1, S**2)


def gamma(n):
    """Gamma(n/2) with the factor sqrt(pi) removed for odd n."""
    if n % 2 == 0:
        return F(factorial(n//2-1))
    k = n//2
    return F(factorial(2*k), 4**k * factorial(k))


def weights(d, size):
    """Enclose H B((3i+2d+1)/2, (3j+1)/2) / sqrt(2 pi)."""
    g = [None] + [gamma(i) for i in range(1, 6*size+2*d+3)]
    roots = [(down(1/(2*PI_HI)), up(1/(2*PI_LO))),
             (down(PI_LO/2), up(PI_HI/2))]
    for n in range(size):
        # Total degree n, second factor of degree j.
        for j in range(size):
            a, b = 3*n+2*d+1, 3*j+1
            factor = S*H*g[a]*g[b]/g[a+b]
            lo, hi = roots[(a % 2)*(b % 2)]
            scaled = factor*lo // 1
            assert 0 <= scaled and factor*hi <= scaled+3
            yield n, j, scaled


def build(d, degree, p=None):
    # f[n][i] multiplies y^i z^(n-i).
    rhs = [[0]*(n+1) for n in range(2*degree+1)]
    f = []
    if d == 1:
        p = []
    table = [[0]*(degree+1) for _ in range(degree+1)]
    for n, j, k in weights(d, degree+1):
        table[n][j] = k
    drift = H**2 * S**2 / 12
    # Use denominator 12*S^3 so even the linear term is exact.
    drift12 = int(12*drift)
    assert drift12 == 12*drift
    for n in range(degree+1):
        tail = [rhs[n-1][i] // (12*S*S*(i+1)) for i in range(n)]
        if d == 1:
            p.append(tail[-1] if n else S)
        row = [p[n]-sum(tail)] + tail
        f.append(row)
        for i, c in enumerate(row):
            rhs[n+1][i+1] += drift12*c
        # Add all products with max(total F degree, Psi degree) = n.
        for m, j in ([(n, j) for j in range(n+1)] + [(m, n) for m in range(n)]):
            factor = 12*table[m][j]*p[j]
            out = rhs[m+j]
            for i, c in enumerate(f[m]):
                out[i+j] -= factor*c
    if d == 1:
        assert all(not any(row[:-1]) for row in f)
    # Verify the actual residual, including terms above the truncation.
    for n, row in enumerate(f):
        assert sum(row) == p[n]
        for i, c in enumerate(row[1:], 1):
            rhs[n-1][i-1] -= 12*S*S*i*c
    norm = sum(sum(map(abs, row)) for row in f)
    residual = (F(sum(sum(map(abs, row)) for row in rhs), 12*S**3)
                + F(3*norm*sum(map(abs, p)), S**3))
    print("d, coefficient norm, residual (rounded):", d, float(F(norm,S)), float(residual))
    assert norm <= 10**10*S
    assert residual < F(1, 10**(50 if d == 1 else 25))
    return p, f


def block_upper():
    p, _ = build(1, 200)
    _, f = build(3, 200, p)
    mean = sum(F(4*row[0], S*(5+3*n)*(2+n)) for n, row in enumerate(f))
    return 1/T + T**2/24 * (mean + F(1, 10**6))


def zero_saving(M=1200, N=1200, K=2000):
    """Lower bound on the mean normalized gain at a block boundary."""
    # Tabulate lower bounds for cos²(pi k/(2K)), in reverse order.
    scale = 10**10
    cos2 = []
    for k in range(K, -1, -1):
        x = (PI_HI*k/(2*K))**2
        term = total = F(1)
        for i in range(1, 8):
            term *= -x/(2*i*(2*i-1))
            total += term
        cos2.append(int(scale * max(total, 0)**2))
    assert cos2 == sorted(cos2)

    def hit(i, j):
        """Largest k with cos²(pi k/2K) certified at least i/j."""
        return K - bisect_left(cos2, (scale*i+j-1)//j)

    # Each row lists floor(6N f(i/M,j/M)), unimodal by concavity.
    # Store both sides up to the maximum, each in increasing order.
    rows = []
    for i in range(1, M+1):
        vals = [N*(12*i*j*M*M-(i+j)**4)//(2*M**3*(i+j)) for j in range(1,M+1)]
        peak = max(vals)
        mode = vals.index(peak)
        rows.append((peak, vals[:mode+1], vals[::-1][:M-mode]))

    total = 0
    for n in range(1, N+1):
        lo, hi = [M+1]*(K+1), [0]*(K+1)
        for i,(peak,a,b) in enumerate(rows,1):
            if peak >= n:
                l, r = 1+bisect_left(a,n), M-bisect_left(b,n)
                p = hit(l,r)
                lo[p] = min(lo[p], i)
                hi[p] = i
        # Sweep probability levels k/K downwards, keeping the outermost
        # left-axis indices with certified right-axis probability >= k/K.
        left, right = M+1, 0
        for k in range(K,0,-1):
            left, right = min(left,lo[k]), max(right,hi[k])
            if left <= right:
                total += hit(left,right)
    return F(total, 6*N*K*K)


def boundary_saving(T):
    """Lower bound on boundary savings per unit time."""
    x = T**3/16
    term = total = F(1)
    for i in range(1, 32):
        term *= x/i
        total += term
    return zero_saving() * 8 * (1 - 1/total) / up(PI_HI*T**5)


if __name__ == '__main__':
    block, gain = block_upper(), boundary_saving(T)
    print("Block upper, gain lower, C upper (rounded):", float(block), float(gain), float(block-gain))
    assert block < F("0.3567928") and gain > F("0.0041776")
    assert block - gain < F('0.3527')
    # Lower bounds on the sample-size factor and the penalised risk ratio.
    assert 16*F("3.58")**2*F("0.3527")**3 < 9
    assert F("1.56")*F("0.3527") < F("0.551")
