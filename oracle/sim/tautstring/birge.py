"""Checks for literature/taut-string.md, section on Birge. Run: python3 oracle/sim/tautstring/birge.py
1. E sup(F_n - F) = Q(n)/(2n), Q Ramanujan's function: exact for n <= 25. It is below sqrt(pi/(8n)).
2. L1 risk of equal bins, bins growing by a fixed factor, and the Grenander estimator. n = 1000, 200 samples.
3. The picture ../../notes/birge-bins.png"""
from fractions import Fraction as Fr
from math import comb, factorial, sqrt, pi
import os
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

def mean_sup(n):                                 # integral of the Birnbaum-Tingey formula
    e = Fr(1, n+1)
    for j in range(1, n):
        a = Fr(j, n)
        for i in range(n-j+1):
            p = j-1+i
            e += comb(n, j)*comb(n-j, i)*(-1)**i*((1-a**(p+2))/(p+2) - a*(1-a**(p+1))/(p+1))
    return e
def Q(n):
    s, p = 0, 1.
    for k in range(1, n+1):
        s += p; p *= 1-k/n
        if p < 1e-18: break
    return s
assert all(mean_sup(n) == sum(Fr(factorial(n), factorial(n-k)*n**k) for k in range(1, n+1))/(2*n) for n in range(1, 26))
print("largest mean over bound:", max(Q(n)/sqrt(pi*n/2) for n in [*range(1, 3000), *range(3000, 200001, 5000)]))

rng = np.random.default_rng(1)
t = 1000.; H = t/np.log1p(t); S = np.log1p(H)    # decreasing on [0,1], at most H
dens = {"hyperbola": (lambda x: H/(1+t*x), lambda u: np.expm1(u*np.log1p(t))/t),
        "line 2(1-x)": (lambda x: 2*(1-x), lambda u: 1-np.sqrt(1-u))}
g = np.unique(np.r_[np.expm1(np.linspace(0, 1, 60001)*np.log1p(1e5))/1e5, np.linspace(0, 1, 20001)])
mid, dg = (g[1:]+g[:-1])/2, np.diff(g)
def loss(e, h, f): return np.sum(np.abs(h[np.clip(np.searchsorted(e, mid, side="right")-1, 0, len(h)-1)]-f(mid))*dg)
def hist(x, e): return np.histogram(x, e)[0]/len(x)/np.diff(e)
def growing(p, S): return np.r_[np.expm1(np.linspace(0, S, p+1))/np.expm1(S)]
def grenander(x):
    n = len(x); st = []
    for a, b in zip(np.r_[0, np.sort(x), 1], np.r_[np.arange(n+1)/n, 1]):
        while len(st) > 1 and (st[-1][1]-st[-2][1])*(a-st[-2][0]) <= (b-st[-2][1])*(st[-1][0]-st[-2][0]): st.pop()
        st.append((a, b))
    st = np.array(st); return st[:, 0], np.diff(st[:, 1])/np.diff(st[:, 0])
n, R = 1000, 200
print(f"H {H:.1f}  S {S:.2f}")
for name, (f, inv) in dens.items():
    xs = [inv(rng.random(n)) for _ in range(R)]
    def risk(e): v = [loss(e, hist(x, e), f) for x in xs]; return np.mean(v), np.std(v)/sqrt(R)
    ks = range(100, 201, 10) if name == "hyperbola" else range(5, 16)
    eq = min((risk(np.linspace(0, 1, k+1)), k) for k in ks); gr = min((risk(growing(p, S)), p) for p in range(8, 50, 2))
    G = [grenander(x) for x in xs]; v = [loss(e, h, f) for e, h in G]
    print(f"{name:12s} equal {eq[0][0]:.3f} (se {eq[0][1]:.4f}, {eq[1]} bins)  growing {gr[0][0]:.3f} (se {gr[0][1]:.4f}, {gr[1]} bins)"
          f"  Grenander {np.mean(v):.3f} (se {np.std(v)/sqrt(R):.4f}, {np.mean([len(h) for e, h in G]):.0f} bins)")

# picture: f(x) = H/(1+tx) with a gentler peak
BLUE, SOFT, INK, GREY, LINE = "#257de0", "#dce9f9", "#191919", "#666666", "#dddddd"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.labelcolor": GREY, "xtick.color": GREY, "ytick.color": GREY, "axes.edgecolor": LINE})
t = 60.; H = t/np.log1p(t); x = np.expm1(np.random.default_rng(4).random(n)*np.log1p(t))/t; u = np.linspace(0, 1, 4000)
fig, ax = plt.subplots(1, 2, figsize=(10, 4.1), sharey=True, layout="constrained")
for a, e, s in ((ax[0], np.linspace(0, 1, 13), "12 equal bins"), (ax[1], growing(12, np.log1p(t)), "12 bins, each wider by the same factor")):
    a.stairs(hist(x, e), e, fill=True, color=SOFT); a.stairs(hist(x, e), e, color=BLUE, lw=1.5); a.vlines(e, 0, np.r_[hist(x, e), 0], color=BLUE, lw=1)
    a.plot(u, H/(1+t*u), color=INK, lw=1.6)
    a.set_title(s, loc="left", fontsize=12.5, weight="bold", color=INK); a.set(xlim=(-.01, 1.01), ylim=(0, 16), xlabel="x")
    for k in ("top", "right"): a.spines[k].set_visible(False)
ax[0].set_ylabel("Density"); ax[0].text(.10, 5.2, "the density", fontsize=11, color=INK); ax[0].annotate("", (.045, 4.2), (.10, 5.3), arrowprops=dict(arrowstyle="-", color=GREY, lw=.8))
fig.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../notes/birge-bins.png"), dpi=200)
