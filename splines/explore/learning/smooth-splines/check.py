"""Sanity checks for smooth-splines.md (local model, discretized white noise).
A: break cost (Lemma 2): b_i = 0 off the break, decay of e, size against the bound.
B: the two-curve noise (Step 5): even cells do not see nu, odd cells see q.
Run: python3 check.py   (about 20 seconds, one core)"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from math import factorial
rng = np.random.default_rng(1)

def bsplines(t, s, x):
    """All B-splines of order s on the knot list t (with multiplicity), at x."""
    t = np.asarray(t, float)
    N = [((x >= t[i]) & (x < t[i+1])).astype(float) for i in range(len(t)-1)]
    for k in range(2, s+1):
        new = []
        for i in range(len(t)-k):
            a = t[i+k-1]-t[i]; b = t[i+k]-t[i+1]
            v = np.zeros_like(x)
            if a > 0: v += (x-t[i])/a*N[i]
            if b > 0: v += (t[i+k]-x)/b*N[i+1]
            new.append(v)
        N = new
    return np.array(N)

def knots(z, s, T, y=None):
    inner = sorted(list(z) + ([y]*s if y is not None else []))
    return [0.]*s + inner + [T]*s

T, M = 30., 60000
dx = T/M; x = (np.arange(M)+.5)*dx
def onb(B):
    nr = np.sqrt((B**2).sum(1)*dx)
    keep = nr > 0
    return B[keep]/nr[keep, None], keep

print("A: s, max|b_i| off the break, max|b_i| at it, worst fitted decay, worst cost/bound, smallest Gram eigenvalue")
for s in (2, 3, 4):
    off = at = 0; dec = 0; ratio = 0; eig = 9
    for rep in range(25):
        gaps = np.exp(rng.uniform(np.log(.01), np.log(3), 400))
        z = np.cumsum(gaps); z = z[z < T-.01]
        ends = np.r_[0, z, T]
        near = [i for i in range(s, len(ends)-1-s) if 8 < ends[i] < 22 and ends[i+1]-ends[i] > .1]
        if not near: continue
        j = rng.choice(near); y = .5*(ends[j]+ends[j+1])
        dF = x**s/factorial(s) + rng.normal(size=M)/np.sqrt(dx)     # density of the data
        target = 1.3*x**s/factorial(s)                               # M, a wrong derivative
        BV, _ = onb(bsplines(knots(z, s, T), s, x))
        tb = knots(z, s, T, y); B = bsplines(tb, s, x)
        BB, keep = onb(B); idx = np.where(keep)[0]
        def fit(A, h): return np.linalg.solve(A@A.T*dx, A@h*dx)@A
        gV = fit(BV, dF); gB = fit(BB, dF)
        has = np.array([y in tb[i:i+s+1] for i in idx])
        b = BB@(dF-gV)*dx
        off = max(off, abs(b[~has]).max()); at = max(at, abs(b[has]).max())
        G = BB@BB.T*dx; eig = min(eig, np.linalg.eigvalsh(G)[0])
        a = np.linalg.solve(G, b); c = np.where(has)[0]
        dist = np.maximum(np.maximum(c[0]-np.arange(len(a)), np.arange(len(a))-c[-1]), 0)
        big = dist >= 3
        with np.errstate(divide='ignore'):
            dec = max(dec, np.exp((np.log(abs(a[big])/np.linalg.norm(b))/dist[big]).max()))
        cost = ((gB-target)**2).sum()*dx-((gV-target)**2).sum()*dx
        D = gV-x**s/factorial(s)
        te = np.r_[0, z, T]; cell = np.searchsorted(te, x)-1
        mass = np.bincount(cell, D**2*dx, minlength=len(te)-1); lam = np.diff(te)
        bound = (b**2).sum()+sum(.8**abs(k-j)*(mass[k]+lam[k]**(2*s+1)) for k in range(len(lam)))
        ratio = max(ratio, cost/bound)
    print(s, f"{off:.1e} {at:.2f} {dec:.2f} {ratio:.2f} {eig:.3f}")

print("B: s, largest difference of even fit to P(Phi), of odd fit to P(Phi+q), and zeta at L")
for s in (2, 3):
    L = 12; m = 1000; dx2 = 1/m; v = (np.arange(L*m)+.5)*dx2
    Leg = np.array([v**k for k in range(s)])
    w = v**s/factorial(s); q = .05*(w-np.linalg.lstsq(Leg.T, w, rcond=None)[0]@Leg)
    nu = np.zeros_like(v); H = [slice(j*m, (j+1)*m) for j in range(L)]
    for j in range(L):
        # moments of q over [0,(2i+1)h], put with sign + on H_2i and - on H_2i+1
        end = (2*(j//2)+1)*m
        mom = Leg[:, :end]@q[:end]*(1 if j % 2 == 0 else -1)
        A = Leg[:, H[j]]; nu[H[j]] = np.linalg.solve(A@A.T, mom)@A
    def pw(cells, h):
        out = np.zeros_like(h)
        for c in cells:
            A = Leg[:, c]; out[c] = np.linalg.lstsq(A.T, h[c], rcond=None)[0]@A
        return out
    even = [slice(2*i*m, (2*i+2)*m) for i in range(L//2)]
    odd = [H[0]]+[slice((2*i+1)*m, (2*i+3)*m) for i in range(L//2-1)]+[H[-1]]
    print(s, f"{abs(pw(even, w+nu)-pw(even, w)).max():.1e} {abs(pw(odd, w+nu)-pw(odd, w+q)).max():.1e} {nu.sum()*dx2:.1e}")
