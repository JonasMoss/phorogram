"""Two-sided bounds showing that the profile of the midpoint-only oracle is not constant.

G(h) = (h^3/16 - chi^2_1 + G' + G'')^+ with G', G'' independent copies of G(h/2).
The map is increasing in h^3/16, -chi^2 and the laws of G', G'' (stochastic order).
So rounding to a grid downwards everywhere gives a lower bound for E G(h), upwards an
upper bound. Start at a small width h0 with
    0 <= G(h0) <= sum over all descendants of width^3/16 = h0^3/12.
e(h) = h^3/12 + 1 - E G(h). For the limit P = lim_k e(2^k h)/(2^k h):
e(2h) = 2 e(h) - D(2h) with 0 <= D(2h) <= E(chi^2-(2h)^3/16)^+, so P <= e(h)/h and
P >= e(h)/h - sum_{k>=1} D(2^k h)/(2^k h).
Floating point: every law is a convolution of probability vectors by FFT, whose error is
below 1e-12 per entry; `slack` adds a generous allowance for it.
"""
import math, sys, numpy as np
from numpy.fft import rfft, irfft

def tails(t):
    a = np.array([math.erfc(math.sqrt(x/2)) for x in t])
    return a

def mean_G(h, levels, d, up, chi_top=60.):
    n = int(chi_top/d); t = d*np.arange(n+1); S = tails(t)
    cell = S[:-1]-S[1:]                      # mass of [k d,(k+1) d)
    chi = np.zeros(n+1)
    if up: chi[:-1] = cell; chi[-1] = S[-1]  # chi^2 rounded down
    else: chi[1:] = cell; chi[-1] += S[-1]   # rounded up; the tail is handled by G >= 0
    w = h/2**levels
    g = np.array([1.])
    if up: g = np.zeros(math.ceil(w**3/12/d)+1); g[-1] = 1
    for j in range(levels):
        w *= 2; s = w**3/16/d; s = math.ceil(s) if up else math.floor(s)
        m = 2*len(g)-1+n; size = 1 << m.bit_length()
        f = rfft(g, size)**2*rfft(chi[::-1], size)
        y = np.maximum(irfft(f, size)[:m], 0) # y[k] sits at k-n+s
        z = max(0, n-s)                       # index of value 0
        g = y[z:].copy() if s <= n else np.concatenate([np.zeros(s-n), y])
        g[0] += y[:z].sum()
    return d*(np.arange(len(g))*g).sum(), abs(g.sum()-1), len(g)

def bounds(h, levels, d):
    lo, e1, n1 = mean_G(h, levels, d, False); hi, e2, n2 = mean_G(h, levels, d, True)
    slack = 1e-6
    tail = sum(4*math.exp(-(2**k*h)**3/32) for k in range(1, 6))
    return (h**3/12+1-hi)/h-slack-tail, (h**3/12+1-lo)/h+slack, (e1, e2, n1, n2)

if __name__ == '__main__':
    d = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
    for h in (5.12, 7.24):
        for lev in (6, 7, 8): print(h, lev, d, *bounds(h, lev, d), flush=True)
