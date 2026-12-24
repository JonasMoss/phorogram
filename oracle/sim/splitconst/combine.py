"""Estimate C_S - C from runs of menus.cpp.
python3 combine.py MESH64 [MESH64 ...] -- MESH32 [...] -- FINE256 [...]

Let x_m(L) be the cost of menu S minus the cost of free knots at mesh 1/m on intervals of
length L (common paths). Steps:
1. Control variate: the menu {1/2} has the exact cost 0.72302 at every L = 8, 16, ...
2. x_m(L) = E_m + a L^(-1/2) + b/L is fitted for L >= 8 by generalized least squares.
   b/L is the cost of the ends, a L^(-1/2) the gain from choices at the top of the tree.
3. C_S - C = E_m + (phi(m)-C) + (change of the menu's cost from mesh 1/m to 0).
   phi(m)-C comes from ../placement/multilevel.txt. The change is measured to 1/256 on
   common paths at lengths 4 to 16, and the rest is a geometric series with ratio 0.6.
`range` = 2 standard errors + the change of E_m if the exponent 1/2 is replaced by 3/4
+ half of the extrapolated rest in the mesh. It is a judgement.
"""
import sys, numpy as np
HALF, C = .72302, .2197
PHI = {64: .0257, 32: .0382}
def read(files):
    D = {}
    for f in files:
        for l in open(f).read().split('\n')[:-1]:
            a = l.split()
            if len(a) == 6: D.setdefault((int(a[0]), a[2], int(a[3])), []).append((float(a[4]), float(a[5])))
    return {k: np.array(v) for k, v in D.items()}
se = lambda x: x.std(ddof=1)/len(x)**.5
def fit(D, m, name, e, control=True):
    Ls = sorted(k[2] for k in D if k[0] == m and k[1] == name and k[2] >= 8)
    n = min(len(D[k]) for k in D if k[0] == m)
    Y = np.array([D[(m, name, l)][:n, 1] for l in Ls])
    if control:
        Z = np.array([D[(m, '50', l)][:n, 0]-HALF for l in Ls])
        for i in range(len(Ls)):
            z = Z[i]-Z[i].mean(); Y[i] = Y[i]-(Y[i]@z)/(z@z)*Z[i]
    X = np.array([[1, l**-e, 1/l] for l in Ls])
    if e == 0: X = X[:, [0, 2]]
    W = np.linalg.inv(np.cov(Y)/n); H = np.linalg.inv(X.T@W@X); y = Y.mean(1); c = H@X.T@W@y; r = y-X@c
    return c[0], H[0, 0]**.5, r@W@r, len(Ls)-X.shape[1]
def mesh(F, name, m):
    k = [2**j for j in range(int(np.log2(m)), 9)]
    if name in ('50',) or (256, name, 16) not in F: return 0, 0, 0
    n = min(len(F[(a, name, l)]) for a in k for l in (4, 8, 16))
    g = [sum(F[(a, name, l)][:n, 0] for l in (4, 8, 16))/3 for a in k]
    d = g[-1]-g[0]; more = (g[-1]-g[-2])*1.5
    return (d+more).mean(), se(d+more), abs(more.mean())
if __name__ == '__main__':
    args = [[]]
    for a in sys.argv[1:]:
        if a == '--': args.append([])
        else: args[-1].append(a)
    A, B, F = map(read, args)
    print('menu       q | mesh 1/64: E, se, chi2/df, mesh corr, C_S-C | mesh 1/32: same | combined C_S-C  se  range  C_S/C')
    qs, ex = [], []
    for name in dict.fromkeys(k[1] for k in A):
        q = int(name[1:]) if name[0] == 'e' else name.count('-')+1
        out = []; est = []
        for D, m in ((A, 64), (B, 32)):
            e = 0 if q == 1 else .5
            E, s, x, d = fit(D, m, name, e, name != '50'); E2 = fit(D, m, name, e and .75, name != '50')[0]
            mc, ms, more = mesh(F, name, m); v = E+PHI[m]+mc; s = (s*s+ms*ms)**.5
            est.append((v, s, abs(E2-E), more)); out.append('%.4f %.4f %5.1f/%d %+.4f  %.4f' % (E, s, x, d, mc, v))
        v = np.array(est); w = v[:, 1]**-2; c = (v[:, 0]*w).sum()/w.sum(); s = w.sum()**-.5
        print('%-9s %2d |' % (name, q), ' | '.join(out), '| %.4f %.4f %.4f  %.2f' % (c, s, 2*s+v[:, 2].max()+v[:, 3].min()/2, 1+c/C))
        if name[0] == 'e': qs.append(q); ex.append(c)
    print('q (C_S-C):', *['%d: %.3f' % (a, a*b) for a, b in zip(qs, ex)], '  slope %.3f' % np.polyfit(np.log(qs), np.log(ex), 1)[0])
