"""Helpers for the series of version 2. By an AI agent. No human has read this."""
import os, sys
import numpy as np
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, '..')]
import parts2, units
from parts import Density, INF
from tags import Table


def at(m, n=1e4, degrees=(1,), M=400):
    "U_d at one n, or V_n for d = 0, quickly (within a percent or two of the full search)"
    old = units.NS, units.PRICES; units.NS = np.array([float(n)]); units.PRICES = np.r_[1 / units.NS, 10.**-np.arange(2.5, 7.6, .25) * 1e4 / n]
    try:
        t = Table(m); f2 = t.I(t.f**2); free = (m.lo == -INF, m.hi == INF); c = units.Cells(m, units.mesh(m, t, M)); out = []
        for d in degrees:
            if d == 0: T, Z = units.costs(c, np.arange(len(c.x)), 0); out.append(float(f2 + units.path(T, Z, 1 / n, free, 1 / n)[0])); continue
            P, e = units.separate(m, c, d, f2, free, 1); out.append(float(units.spline(m, c, d, f2, free, P, e, 3)[0][0]))
        return out if len(out) > 1 else out[0]
    finally: units.NS, units.PRICES = old


def curvature(m, s, M=900):
    """J_s and F_s for a density without poles: f is a polynomial of degree 11 on each cell of a fine mesh, and that is differentiated. F_s is what one bandwidth costs over the best local
    ones: (int |f^(s)|^2)^(1/(2s+1)) / J_s, at least 1 on a domain where f has mass 1"""
    t = Table(m); x = units.mesh(m, t, M); u, w = np.polynomial.legendre.leggauss(12); C = np.linalg.inv(np.polynomial.legendre.legvander(u, 11)); D = C.copy()
    for _ in range(s): D = np.polynomial.legendre.legder(D, axis=0)
    h = np.diff(x)[:, None] / 2; f = units.value(m, x[:-1, None] + h, h * u); g = np.abs(f @ (np.polynomial.legendre.legvander(u, 11 - s) @ D).T) / h**s; W = h * w; J = (W * np.maximum(f, 0)**(2 * s / (2 * s + 1)) * g**(2 / (2 * s + 1))).sum()
    return float(J), float((W * g * g).sum()**(1 / (2 * s + 1)) / J)


def match(make, level, lo, hi, n=1e4, number=None):
    "the density make(w) with U_1 = level at n, or with number(density) = level"
    number = number or (lambda m: at(m, n)); g = lambda u: np.log(number(make(float(np.exp(u)))) / level); a, b = np.log(lo), np.log(hi); ga, gb = g(a), g(b)
    if ga * gb > 0: raise ValueError(f'the level {level:.3g} is not between {level * np.exp(ga):.3g} at {lo} and {level * np.exp(gb):.3g} at {hi}')
    return make(float(f'{np.exp(brentq(g, a, b, xtol=2e-3)):.5g}'))
