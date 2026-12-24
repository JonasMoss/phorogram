"""Checks of the lower bound proof in split-rate.md.
1. For random partitions K of random Brownian paths: the two lower bounds for the excess
   (removing knots along the merge tree with weights u_w, and adding one zero per cell)
   never exceed F(K) - min F, where the minimum is over all mesh partitions.
2. The combinatorial inequality: sum of (1/2) log+ beta_w <= sum log+ h^3 + 13 (N+1), for N+1 cells.
"""
import numpy as np
rng = np.random.default_rng(5)

def merge_tree(h):
    """list of merges (lo, mid, hi, beta) of the cells h[0..], children before parents"""
    x = np.maximum(np.log(np.maximum(h, 1e-300)), 0)
    cum = np.concatenate([[0], np.cumsum(h)]); out = []
    def build(i, j):                      # block of cells i..j-1
        if j-i <= 1: return
        k = np.arange(i, j); c = i+int((x[i:j]/5+np.log(np.minimum(k-i+1, j-k))).argmax())
        build(i, c); build(c+1, j)
        l, a, d = cum[j]-cum[i], cum[c]-cum[i], cum[j]-cum[c+1]
        left, right = (i, c, c+1), (c, c+1, j)
        if c == i: out.append((i, i+1, j, d*l*l))
        elif c+1 == j: out.append((i, c, j, a*l*l))
        elif d <= a: out.append((c, c+1, j, d*l*l)); out.append((i, c, j, a*l*l))
        else: out.append((i, c, c+1, a*l*l)); out.append((i, c+1, j, d*l*l))
    build(0, len(h)); return out

# 1
worst = np.inf; mono = True
for trial in range(300):
    per, L = 40, 8; n = per*L
    W = np.concatenate([[0], np.cumsum(rng.standard_normal(n))])/per**.5; t = np.arange(n+1)/per
    F = np.zeros(n+1)
    for j in range(1, n+1):
        H = t[j]-t[:j]; F[j] = (F[:j]+H**3/12+(W[j]-W[:j])**2/H).min()
    k = rng.integers(1, 40); K = np.sort(rng.choice(np.arange(1, n), k, replace=False))
    if trial % 3 == 0:                   # partitions close to the optimum: perturb it
        P = [n]; G = F
        while P[-1]:
            j = P[-1]; H = t[j]-t[:j]; P.append(int((F[:j]+H**3/12+(W[j]-W[:j])**2/H).argmin()))
        K = np.unique(np.clip(np.array(P[1:-1]+list(rng.choice(np.arange(1, n), 2)))+0, 1, n-1))
    g = np.concatenate([[0], K, [n]]); h = np.diff(t[g]); inc = np.diff(W[g])
    exc = (h**3/12+inc**2/h).sum()-F[n]
    for eps in (.003, .03, .3):
        s = 0; seen = {}
        for lo, mid, hi, beta in merge_tree(h/eps**(1/3)):
            a, b = t[g[mid]]-t[g[lo]], t[g[hi]]-t[g[mid]]; x, y = W[g[mid]]-W[g[lo]], W[g[hi]]-W[g[mid]]
            Y2 = x*x/a+y*y/b-(x+y)**2/(a+b); bias = a*b*(a+b)/4; u = 1/max(1, beta)
            assert bias <= beta*eps/2+1e-12
            for (p, r), v in seen.items():
                if lo <= p and r <= hi: mono &= v >= u-1e-12
            seen[(lo, hi)] = u; s += u*(Y2-bias)
        worst = min(worst, exc-s)
    add = 0
    for i in range(len(h)):
        a = t[g[i]+1:g[i+1]]-t[g[i]]
        if len(a):
            br = W[g[i]+1:g[i+1]]-W[g[i]]-a/h[i]*inc[i]
            add += max(0, (a*(h[i]-a)*h[i]/4-br**2*h[i]/(a*(h[i]-a))).max())
    worst = min(worst, exc-add)
print('smallest slack', worst, ' weights decrease upwards', mono)

# 2
def slack(x):
    h = np.exp(x)
    return (sum(.5*max(0, np.log(max(b, 1e-300))) for *_, b in merge_tree(h))-3*np.maximum(x, 0).sum())/len(x)
big = -9
for trial in range(4000):
    N = int(rng.integers(2, 200)); kind = trial % 6
    if kind == 0: x = rng.exponential(rng.exponential(5), N)
    elif kind == 1: x = np.where(rng.random(N) < rng.random(), 0, rng.exponential(20))
    elif kind == 2: x = np.arange(N)*rng.exponential(.2)
    elif kind == 3: x = np.array([bin(i+1)[::-1].index('1') for i in range(N)])*rng.exponential(2)
    elif kind == 4: x = np.arange(N)/N*rng.exponential(3)
    else: x = rng.normal(0, 5, N)
    big = max(big, slack(np.clip(x, -60, 60)))
print('random sequences: largest (left - right)/N %.3f' % big)
for N in (30, 100, 300):                 # hill climbing for a bad sequence
    x = rng.exponential(.5, N); v = slack(x)
    for step in range(3000*30//N):
        y = x.copy(); i = rng.integers(N); m = rng.integers(1, 6); y[i:i+m] = np.maximum(0, y[i:i+m]+rng.normal(0, .5))
        w = slack(y)
        if w >= v: x, v = y, w
    print('climbing, N = %d: %.3f' % (N, v))
print('2^15-1 equal cells of length 1: %.3f' % slack(np.zeros(2**15-1)))
