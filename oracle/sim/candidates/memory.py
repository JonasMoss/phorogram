"""How fast a tree forgets its starting scale, for the tested middle rule. Exact recursion, no simulation.

At each node the candidate nearest the middle, among M uniform ones, is cut if that lowers the loss.
The noise terms are independent chi-squares given the tree. |2p*-1| = y has density M(1-y)^(M-1).
F(l) = expected cost minus the root noise, cost per length (F(l)+1)/l, as in exact_one.py.
Prints M (0 = exact midpoint), grid size, j, the modulus and angle of the first harmonic
2 mean_s G(2^(j+s)) exp(-2 pi i s), and the mean of G over the octave.  python memory.py M gridsize
"""
import sys
import numpy as np
from math import erf
t = np.linspace(0, 8, 20001); ERF = np.array([erf(x) for x in t])
x, w = np.polynomial.legendre.leggauss(200); w = w/2; v = (x+1)/2
def solve(M, n, J=12):
    y = 1-(1-v)**(1/M) if M else 0*v
    lo, hi = np.log(.02), J*np.log(2)+1e-9; X = np.linspace(lo, hi, n); g = np.zeros(n); h = X[1]-X[0]
    for i in range(n):
        l = np.exp(X[i]); a = l**3*(1-y*y)/16
        q = np.interp(np.sqrt(a/2), t, ERF, right=1.); m = q-np.sqrt(2*a/np.pi)*np.exp(-a/2)
        own = np.sum(w*((1-q)*l**3/12+m))/l
        for _ in range(60):
            s = own
            for p in ((1+y)/2, (1-y)/2):
                z = np.log(np.maximum(l*p, .02))
                s += np.sum(w*q*p*np.interp(z, X[:i+1], g[:i+1]))
            if abs(s-g[i]) < 1e-13: break
            g[i] = s
    return lambda s: np.interp(np.log(s), X, g)+1/s
def harmonic(G, j):
    s = np.arange(256)/256
    return 2*np.mean(G(2.**(j+s))*np.exp(-2j*np.pi*s))
if __name__ == "__main__":
    M, n = int(sys.argv[1]), int(sys.argv[2])
    G = solve(M, n); out = []
    for j in range(3, 12):
        z = harmonic(G, j); out.append(f"{M},{n},{j},{abs(z):.3e},{np.angle(z):.3f},{np.mean(G(2.**(j+np.arange(256)/256))):.5f}\n")
    sys.stdout.write("".join(out))
