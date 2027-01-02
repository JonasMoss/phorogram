"""New kinds of parts for version 2, and the sample size at which two densities can be told apart. By an AI agent. No human has read this.

Importing this file adds the kinds to parts.KINDS. The rules for a kind are in parts.py. All new densities fall on [0,1]. Those that jump to zero at t = 1
are for all of [0,1], like `purepole`, and the others also fit inside an interval, like `pole`.

    logpole(g, k)      (1-t)^k (1 + log 1/t)^g         k = 0 jumps, k = 1 ends in a corner, k = 2 without one, and k = 5 has four continuous derivatives at t = 1
    pureshift(b, d)    (t+d)^-b                        the bounded partner of `purepole`. It jumps
    shift(b, d)        (t+d)^-b - (1+d)^-b             the bounded partner of `pole`. It ends in a corner
    twoterm(b, c, k)   t^-b (1 + c t^k), -1 <= c < 0   it jumps unless c = -1. And c = -1, k = b is `pole`

What the old kinds do already, so that nothing is added here:
    a pole with a smooth outer end      beta(a = 1 - b, b = m), which is t^-b (1-t)^(m-1). Four continuous derivatives need m > 5. At m = 5 the fourth one jumps
    two terms with c > 0                a mixture of purepole(b) and t^(k-b), which is power(k-b), uniform or purepole(b-k). The weights are as 1/(1-b) to c/(1-b+k)
    one rough point of order e          power(e) with loc = x0 and scale = 1 - x0, on top of a line. Its other end is the end of the domain

A logarithmic pole is weaker than every power, so its exponent is 0 from below. It is listed as LOG, a negative number that changes no sum. So the code of version 1 sees a pole."""
import os, sys
import numpy as np
from scipy import special as sp
from scipy.optimize import brentq
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from parts import KINDS, Base, Density, kind
from tags import nodes
LOG = -1e-300


def new(fn): assert fn.__name__ not in KINDS, f'{fn.__name__} exists already'; return kind(fn)


def climb(F, f, u, t):
    """quantiles of a falling density on [0,1] by Newton's method from t, to the left of them. There F is concave, so the steps never pass the answer, except by rounding.
    The steps are relative to t, so t keeps all its digits near 0"""
    u, t = np.broadcast_arrays(u, t); s = u.shape; u, t = u.ravel(), np.minimum(t.ravel(), 1.); go = np.arange(len(u))
    for _ in range(80):
        x = t[go]; y = f(x); z = np.where(y > 0, (u[go] - F(x)) / y, 0.); t[go] = np.minimum(x + np.maximum(z, -1e-9 * x), 1.); go = go[z > 1e-15 * x]
        if not len(go): break
    return t.reshape(s)


@new
def logpole(g, k=0):
    """proportional to (1-t)^k (1 + log 1/t)^g, g > 0 and k = 0, 1, 2, ... With L = 1 + log 1/t the integral of s^j (1 + log 1/s)^g over [0,t] is
    e^(j+1) (j+1)^(-g-1) Gamma(g+1, (j+1) L)"""
    if g <= 0 or k != int(k) or k < 0: raise ValueError('logpole: g > 0 and a whole k >= 0')
    j = np.arange(int(k) + 1.); a = (-1)**j * sp.binom(k, j) * np.exp(j + 1) * (j + 1)**(-g - 1); Q = lambda L: sum(v * sp.gammaincc(g + 1, (i + 1) * L) for i, v in zip(j, a)); q = Q(1.); Z = q * sp.gamma(g + 1)
    f = lambda t: (1 - t)**int(k) * (1 - np.log(t))**g / Z; F = lambda t: Q(1 - np.log(t)) / q
    return Base(f, F, lambda u: climb(F, f, u, np.exp(1 - sp.gammainccinv(g + 1, u * q / np.e))), pts=[(0., 1, LOG), (1., -1, max(float(k), 1.))])


def decades(d): return [float(d * 10.**i) for i in range(-1, 20) if d * 10.**i < 1]
@new
def pureshift(b, d):
    "proportional to (t+d)^-b, 0 < b < 1 and d > 0. It jumps to zero at t = 1"
    r = 1 - b; E = np.expm1(r * np.log1p(1 / d)); c = r / E / d             # everything in units of d: f = c (1+t/d)^-b
    return Base(lambda t: c * (1 + t / d)**-b, lambda t: np.expm1(r * np.log1p(t / d)) / E, lambda u: np.minimum(d * np.expm1(np.log1p(u * E) / r), 1.), pts=[(0., 1, 1.), (1., -1, 1.)], mesh=decades(d))
@new
def shift(b, d):
    "proportional to (t+d)^-b - (1+d)^-b, 0 < b < 1 and d > 0: it ends without a jump"
    r = 1 - b; A = (1 + d)**-b; D = d**r
    def g(t): x = t.real; return np.where(x < .5, (t + d)**-b - A, A * np.expm1(-b * np.log1p(np.where(x < .5, 0, t - 1) / (1 + d))))
    def G(t): l = np.log1p(t / d); return t * g(t) + D * (b / r * np.expm1(r * l) + np.expm1(-b * l))     # by parts: t g(t) plus the integral of b s (s+d)^(-b-1)
    Z = float(G(np.array(1.))); f = lambda t: g(t) / Z; F = lambda t: G(t) / Z
    return Base(f, F, lambda u: climb(F, f, u, d * np.expm1(np.log1p(u * Z * r / D) / r)), pts=[(0., 1, 1.), (1., -1, 1.)], mesh=decades(d))
@new
def twoterm(b, c, k):
    "proportional to t^-b (1 + c t^k), 0 < b < 1, k > 0 and -1 <= c < 0. For c > 0 use a mixture"
    if not (-1 <= c < 0 < k): raise ValueError('twoterm: -1 <= c < 0 < k. For c > 0 mix purepole(b) and power(k-b)')
    r = 1 - b; p = r * (1 + c) + k; Z = p / (r * (r + k)); q = -c * r / p; h = lambda t: -np.expm1(k * np.log(t))             # h = 1 - t^k, so that no digits cancel
    f = lambda t: t**-b * (1 + c - c * h(t)) / Z; F = lambda t: t**r * (1 + q * h(t))
    return Base(f, F, lambda u: climb(F, f, u, (u / (1 + q))**(1 / r)), pts=[(0., 1, -b), (1., -1, 1.)])


# ---------------------------------------------------------------- when can two densities be told apart?
def hellinger(f, g):
    """H^2, the integral of (sqrt f - sqrt g)^2, without a factor 1/2. The nodes are those of the mixture of f and g, so they know the special points of both.
    Nothing is subtracted from 1, so small values keep their digits"""
    c, d, w = nodes(Density(f.domain, *f.spec, *g.spec))
    with np.errstate(all='ignore'): y = w * (np.sqrt(f.at(c, d)[0]) - np.sqrt(g.at(c, d)[0]))**2
    return float(y[np.isfinite(y)].sum())
def apart(f, g):
    """n = 1/H^2. With so many observations the affinity of the two samples is (1 - H^2/2)^n, about exp(-1/2) = 0.61. So the two errors of the best test add up to
    between 0.2 and 0.61: below this n no test is good, and at a few times this n there is a good one"""
    return 1 / hellinger(f, g)
def partner(n, f, make, lo=1e-16, hi=1.):
    "the d between lo and hi for which apart(f, make(d)) = n. make(d) is a Density that tends to f as d falls"
    h = lambda u: np.log(apart(f, make(float(np.exp(u)))) / n); a, b = np.log(lo), np.log(hi); p, q = h(a), h(b)
    if not p > 0 > q: raise ValueError(f'partner: n has to be between {n * np.exp(q):.3g} and {n * np.exp(p):.3g}')
    return float(np.exp(brentq(h, a, b, xtol=1e-12, rtol=1e-14)))
