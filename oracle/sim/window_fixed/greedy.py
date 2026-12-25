"""Upper bound for greedy splitting with known f, cuts at fractions within eps of 1/2 (Proposition 2 of notes/window-fixed.md).
python greedy.py e0 e1 l0 l1 l2 ... : for each cell [l_i, l_{i+1}] an upper bound for the mean cost, valid on the whole cell and for all eps in [e0,e1].
Root: upper sums over a grid of cells of three normal variables. Children: closed forms."""
import sys
import numpy as np
from math import sqrt, pi, erf, exp
Phi = np.vectorize(lambda x: (1 + erf(x / sqrt(2))) / 2)
phi = lambda x: np.exp(-x * x / 2) / sqrt(2 * pi)

def root(l, e, nx=600, nd=160):
    """E min(l^3/12, min_p(l^3/12 - a_p + Z_p^2)), p in {1/2-e, 1/2, 1/2+e}, from above."""
    q = .25 - e * e; am, aw = l**3 / 16, l**3 * q / 4; b = l**3 / 12
    x = np.concatenate([[0], np.linspace(0, 6, nx + 1)[1:], [np.inf]])      # x>=0 by symmetry, factor 2
    d = np.concatenate([[-np.inf], np.linspace(-6, 6, nd + 1), [np.inf]])
    pd = np.diff(Phi(d)); px = 2 * np.diff(Phi(x))
    # Z at 1/2-e: R = (1-2e) x sqrt(l)/2 + sqrt(l e(1-2e)) n, divided by sqrt(l q)
    al, be = (1 - 2 * e) / 2 / sqrt(q), sqrt(e * (1 - 2 * e)) / sqrt(q)
    tot = 0.
    for i in range(len(px)):
        if not np.isfinite(x[i + 1]): tot += px[i] * b; continue
        lo, hi = al * x[i] + be * d[:-1], al * x[i + 1] + be * d[1:]
        w = np.minimum(b, b - aw + np.maximum(lo**2, hi**2))                 # inf in the outer cells gives b
        m = min(b, b - am + x[i + 1]**2)
        # E min(m, w1, w2) with w1, w2 independent with the same law
        v = np.minimum(w, m); o = np.argsort(v); vs, ps = v[o], pd[o]; tail = np.cumsum(ps[::-1])[::-1]
        tot += px[i] * np.sum(vs * (tail**2 - np.append(tail[1:], 0)**2))
    return tot

def h(a, s, sig):
    """E (a-(sN+sig)^2)^+"""
    r = sqrt(a); u, v = (r - sig) / s, (-r - sig) / s
    P = Phi(u) - Phi(v)
    return (a - sig**2 - s * s) * P + s * s * (u * phi(u) - v * phi(v)) + 2 * s * sig * (phi(u) - phi(v))

def cell(l0, l1, e0, e1, nu=64):
    """valid for all l in [l0,l1] and all windows eps in [e0,e1]"""
    w = .5 - e1; us = np.linspace(.5 - e1, .5 + e1, nu + 1)
    s = lambda u: sqrt(2 - u / w)
    H = [float(h((l0 * u)**3 / 16, s(u), 0.)) for u in us]                    # increasing in u and in l
    h0 = min(H[i] + H[nu - 1 - i] for i in range(nu))                         # u in [us_i,us_{i+1}], the other part >= us_{nu-1-i}
    k = sqrt((l1 * us[-1])**3 / 16) / s(us[-1]); c = erf(k / sqrt(2)) - 2 * k * float(phi(k))   # P(chi^2_3 <= a/s^2)
    Es = (.5 + e1) * (sqrt(1.84 * 2 * e1) / w + 2 * e1 / (w * (.5 + e1)) / 2)**2   # bound for E sigma^2, free of l
    P = erf(sqrt(l0**3 / 32)); r = root(l1, e0)
    return r - P * h0 + 2 * c * Es, r, P, h0, c, Es

if __name__ == '__main__':
    e0, e1 = float(sys.argv[1]), float(sys.argv[2]); ls = [float(x) for x in sys.argv[3:]]
    for a, b in zip(ls, ls[1:]):
        print('%g,%g,%g,%g,' % (e0, e1, a, b) + ','.join('%.4f' % z for z in cell(a, b, e0, e1)), flush=True)
