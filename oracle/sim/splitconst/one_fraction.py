"""Constant of the oracle that may only cut at one fixed fraction p. No simulation.

Cutting a cell of width h at p saves (h^3-(ph)^3-(qh)^3)/12 = p q h^3/4 of bias and
adds the square of a standardized Brownian bridge value, a chi^2_1 variable that is
independent of everything inside the two children and of the cell's own increment.
So the best net gain from cutting a cell satisfies, with independent terms,
    G(h) = (p q h^3/4 - chi^2_1 + G'(p h) + G''(q h))^+ ,
and the expected cost of the cell is e(h) = h^3/12 + 1 - E G(h).
Laws live on a grid of step d. Masses are assigned to grid points so that means are
exact (linear splitting between neighbours).

For p != 1/2 with dense log lengths, let g(x) = e(exp x)/exp x. Then
A(x) = p int_{x+log p}^x g + q int_{x+log q}^x g has A' = -(defect), the defect
vanishes once cells of length exp(x) are always cut, and C_p = A(x)/mu with
mu = -p log p - q log q.
"""
import math
import numpy as np
from numpy.fft import rfft, irfft

def fast_len(n):
    best = 1 << (n-1).bit_length()
    for odd in (3, 5, 9, 15):
        k = odd
        while k < n: k *= 2
        best = min(best, k)
    return best

HMIN = 0.02       # narrower cells are never cut

def chi_cells(d, n):
    # law of chi^2_1 on the grid 0,d,2d,... with exact mean, by second differences
    # of the integrated survival function
    t = d*np.arange(n+1)
    tail1 = np.array([math.erfc(math.sqrt(x/2)) for x in t])
    tail3 = tail1+np.sqrt(2*t/math.pi)*np.exp(-t/2)
    call = tail3-t*tail1                  # E (X-t)^+
    w = np.empty(n)
    w[1:] = (call[:-2]-2*call[1:-1]+call[2:])/d
    w[0] = 1-(call[0]-call[1])/d
    return w

class Solver:
    def __init__(self, d, chi_top=60.):
        self.d = d
        self.chi = chi_cells(d, int(chi_top/d))
        self.cache = {}
    def law(self, h, p):
        """(mean of G(h), law of G(h) on the grid)"""
        key = round(np.log(h)*1e9)
        if key in self.cache: return self.cache[key]
        if h < HMIN:
            r = (0., np.array([1.]), 0.)
        else:
            q = 1-p
            _, a, _ = self.law(p*h, p); _, b, _ = self.law(q*h, p)
            nc = len(self.chi)
            n = fast_len(len(a)+len(b)+nc)
            f = rfft(a, n)*rfft(b, n)*rfft(self.chi[::-1], n)
            y = irfft(f, n)[:len(a)+len(b)+nc-2]
            # y[k] is the mass at (k-(nc-1)) d; shift by s = p q h^3/4
            s = p*q*h**3/4/self.d; i = int(np.floor(s)); u = s-i
            z = np.zeros(len(y)+1); z[:-1] += (1-u)*y; z[1:] += u*y
            pos = np.arange(len(z))-(nc-1)+i
            neg = pos <= 0
            g = np.zeros(max(pos[-1], 0)+1)
            g[0] = z[neg].sum(); m = ~neg; g[pos[m]] = z[m]
            defect = -(pos[neg]*z[neg]).sum()*self.d
            # drop a numerically empty top
            c = np.cumsum(g[::-1])[::-1]; g = g[:max(1, np.searchsorted(-c, -1e-14))]
            r = ((np.arange(len(g))*g).sum()*self.d, g, defect)
        self.cache[key] = r
        return r
    def cost(self, h, p):
        return (h**3/12+1-self.law(h, p)[0])/h

def half_profile(d, phases, top):
    out = []
    for r in phases:
        s = Solver(d); out.append(s.cost(top*2.**(r-1), .5))
    return np.array(out)

def constant(p, d, top, nodes):
    x, w = np.polynomial.legendre.leggauss(nodes)
    q = 1-p; mu = -p*np.log(p)-q*np.log(q); tot = 0
    for a in (p, q):
        l = -np.log(a)
        for xi, wi in zip(x, w):
            s = Solver(d)
            tot += a*l*wi/2*s.cost(top*np.exp(-l*(1+xi)/2), p)
    return tot/mu
