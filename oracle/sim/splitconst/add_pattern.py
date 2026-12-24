"""Does a second pattern help halving? Same Brownian paths for all menus.

All nodes are intervals of length s = 2^i whose left end is a multiple of s/2, so the best
trees for halving, for halving with (1/4,1/2,1/4) and for halving with (1/2,1/4,1/4) follow
by dynamic programming. The profile is at the phase of the length 2^k.

    python3 add_pattern.py       a few seconds
"""
import numpy as np
rng = np.random.default_rng(5)
L, FINE, N = 64, 8, 4000                     # length, points per unit, paths
def run(length, fine, paths, extra):
    n = length*fine; W = np.zeros((paths, n+1))
    W[:, 1:] = np.cumsum(rng.normal(size=(paths, n)), 1)/fine**.5
    out = []
    for menu in extra:
        V = {}; s = 2
        while s <= n:
            o = np.arange(0, n-s+1, s//2); h = s/fine
            v = h**3/12+(W[:, o+s]-W[:, o])**2/h
            half = lambda q, a: V[q][:, (o+a)//(q//2)]      # value of the nodes [o+a, o+a+q]
            if s >= 4: v = np.minimum(v, half(s//2, 0)+half(s//2, s//2))
            if s >= 8 and menu == 'mid': v = np.minimum(v, half(s//4, 0)+half(s//2, s//4)+half(s//4, 3*s//4))
            if s >= 8 and menu == 'side': v = np.minimum(v, half(s//2, 0)+half(s//4, s//2)+half(s//4, 3*s//4))
            V[s] = v; s *= 2
        out.append(V[n][:, 0]/length)
    return out
for length, fine in ((16, 8), (64, 8), (64, 16)):
    a, b, c = run(length, fine, N, (None, 'mid', 'side'))
    print('length %d, mesh 1/%d: halving %.4f, with 1/4 1/2 1/4 %.4f, gain %.4f(%.0f), with 1/2 1/4 1/4 gain %.1e' %
          (length, fine, a.mean(), b.mean(), (a-b).mean(), 1e4*(a-b).std()/N**.5, abs(a-c).max()))
