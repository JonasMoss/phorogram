"""Two-sided bounds for Theorem 3 of split-constants.md in exact integer arithmetic.

    G(h) = (h^3/16 - chi^2_1 + G' + G'')^+,  G', G'' independent copies of G(h/2),
    e(h) = h^3/12 + 1 - E G(h).
The right side increases in h^3/16, in -chi^2 and in the laws of G', G'' (stochastic order).
Rounding everything down on a grid gives a lower bound for E G(h), everything up an upper one.
Start at h/2^levels, where 0 <= G <= (width)^3/12.

Masses are integers in units of 2^-80 with total exactly 1. Products of laws are exact integer
products. When a product is cut back to 80 bits the lost mass goes to 0 (lower bound) or to the
largest value (upper bound). The distribution function of chi^2_1 comes from its Taylor series in
fixed point with 256 bits and a margin of 2^-176. h and the grid step are rational.
The method and most of the code are the referee's (reviews/split-constants-referee.md).

Usage: python3 certify.py [N ...]   grid step 1/N, default 500 2000 20000
"""
import sys, time
from fractions import Fraction as Fr
from math import isqrt

K, F = 80, 256
ONE = 1 << K
B = F+64

def arctan_inverse(n):                       # arctan(1/n) * 2^B, error below 2^10
    s = t = (1 << B)//n; k = 1; sign = -1
    while t:
        t //= n*n; k += 2; s += sign*(t//k); sign = -sign
    return s

PI = 4*(4*arctan_inverse(5)-arctan_inverse(239))

def chi_cdf(t):
    """lower and upper bound of P(chi^2_1 <= t) in units of 2^-K, for rational 0 <= t <= 40:
    sqrt(2t/pi) sum_k (-1)^k (t/2)^k / (k! (2k+1))"""
    assert 0 <= t <= 40
    n, d = t.numerator, t.denominator
    if n == 0: return 0, 0
    root = isqrt((2*n << (2*F+B))//(d*PI))
    term = 1 << F; s = 0; k = 0
    while term:                              # terms stay below e^20 < 2^29, so errors add up to < 2^60
        s += term//(2*k+1) if k % 2 == 0 else -(term//(2*k+1))
        k += 1; term = term*n//(2*d*k)
    v = root*s >> F; margin = 1 << 80
    return max(0, (v-margin) >> (F-K)), min(ONE, ((v+margin) >> (F-K))+1)

def pack(a, w): return int.from_bytes(b''.join(x.to_bytes(w, 'little') for x in a), 'little')

def multiply(a, b):                          # exact product of polynomials with entries >= 0, sums <= 2^K
    w = (2*K+8)//8+1; n = len(a)+len(b)-1
    raw = (pack(a, w)*pack(b, w)).to_bytes(n*w, 'little')
    return [int.from_bytes(raw[i*w:i*w+w], 'little') for i in range(n)]

def cut_back(a, up):                         # units 2^-2K to 2^-K, total 1
    a = [x >> K for x in a]; lost = ONE-sum(a); assert lost >= 0
    a[-1 if up else 0] += lost
    return a

def mean_gain(h, levels, step, up):
    """exact upper (up) or lower bound of E G(h)"""
    floor = lambda x: x.numerator//x.denominator
    grid = (lambda x: -floor(-x/step)) if up else (lambda x: floor(x/step))
    n = floor(h**3/12/step)+2**(levels+2)+1      # chi^2 is needed on 0..n only, see the assertion
    table = [chi_cdf(step*k) for k in range(n+1)]
    c = [x[1 if up else 0] for x in table]
    for k in range(1, n+1): c[k] = max(c[k], c[k-1])
    if up:                                   # chi^2 rounded down
        chi = [c[1]]+[c[k+1]-c[k] for k in range(1, n)]+[ONE-c[n], 0]
    else:                                    # rounded up; the last entry exceeds every gain
        chi = [0]+[c[k]-c[k-1] for k in range(1, n+1)]+[ONE-c[n]]
    assert sum(chi) == ONE and min(chi) >= 0
    w = h/2**levels
    g = [0]*grid(w**3/12)+[ONE] if up else [ONE]
    for j in range(levels):
        w *= 2; s = grid(w**3/16); m = cut_back(multiply(g, g), up); size = s+len(m)
        assert size-1 <= n
        if j == levels-1:
            total = mean = below = 0         # mean = E (x-chi^2)^+ in steps
            for x in range(size):
                if x >= s: total += m[x-s]*mean
                below += chi[x]; mean += below
            return Fr(total, ONE*ONE)*step
        y = multiply(m, chi[size-1::-1])     # index a+size-1-c has the value s+a-c
        g = y[size-1-s:2*size-1-s]
        g[0] += ONE*ONE-sum(g)               # all negative values
        g = cut_back(g, up)
        while len(g) > 1 and g[-1] == 0: g.pop()

def bounds(h, levels, step):
    """lower and upper bound of e(h)/h"""
    return [(h**3/12+1-mean_gain(h, levels, step, up))/h for up in (True, False)]

if __name__ == '__main__':
    for N in map(int, sys.argv[1:] or (500, 2000, 20000)):
        t = time.time()
        (a, b), (c, d) = (bounds(h, 7, Fr(1, N)) for h in (Fr(512, 100), Fr(724, 100)))
        tail = Fr(1, 10**13)                 # bounds the sum of defects for h >= 5
        print('step 1/%d: P(log 5.12) in [%.10f, %.10f], P(log 7.24) in [%.10f, %.10f], %.0f s'
              % (N, a-tail, b, c-tail, d, time.time()-t), flush=True)
        print('  not constant:', b < c-tail, '  bounds of Theorem 3:', b <= Fr(71975, 10**5) and c-tail >= Fr(72373, 10**5), flush=True)
