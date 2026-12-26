"""Greedy cost per length for M=1 from its integral equation, no simulation.

The noise terms of the nodes are independent chi-squares Z^2 given the tree. With a = l^3 p(1-p)/4,
F(l) = E_p[(1-pi) l^3/12 + m + pi (F(pl)+F((1-p)l))], pi = P(Z^2<a), m = E[Z^2; Z^2<a],
and the cost per length is (F(l)+1)/l. "without noise" cuts if a>1, with pi = m = 1{a>1}.
"""
import numpy as np
from math import erf
t = np.linspace(0, 8, 160001)
ERF = np.array([erf(x) for x in t[::16]])
erfv = lambda x: np.interp(np.minimum(x, 8), t[::16], ERF)
x, w = np.polynomial.legendre.leggauss(400)
p = (x+1)/2; p, w = p**2*(3-2*p), w/2*6*p*(1-p)      # nodes denser at the ends

def solve(noise, n):
    L = np.exp(np.linspace(np.log(.01), np.log(4000), n)); g = np.zeros(n)   # g = F/L
    for i, l in enumerate(L):
        a = l**3*p*(1-p)/4
        if noise:
            q = erfv(np.sqrt(a/2)); m = q-np.sqrt(2*a/np.pi)*np.exp(-a/2)
        else:
            q = m = (a > 1)*1.
        own = np.sum(w*((1-q)*l**3/12+m))/l
        f = lambda s, v: np.interp(np.log(s), np.log(L[:i+1]), v)
        for _ in range(60):                         # the current point enters by interpolation
            v = g[:i+1]; new = own+2*np.sum(w*q*p*f(l*p, v))
            if abs(new-g[i]) < 1e-12: break
            g[i] = new
    return lambda s: np.interp(np.log(s), np.log(L), g)+1/s

# (1600 against 800 grid points: the first agrees to 4 decimals, the second to 0.003)
for noise in (True, False):
    for n in (800, 1600):
        G = solve(noise, n)
        print("greedy" if noise else "without noise", n, " ".join(f"{s}:{G(s):.4f}" for s in (8, 32, 45.25, 256, 430.5, 2000, 4000)))
