"""Finite-N law of M(N)/sqrt(N): limit, exponent, errors. Usage: python fit.py folder [smallest N] [folder with long windows]
Uses the value at the smallest rate and the coupled increments between successive rates.
Statistical errors by resampling windows; the spread between forms shows the extrapolation error."""
import math, random, sys
from estimate import read
def solve(A, b):
    n = len(b); A = [r[:]+[c] for r, c in zip(A, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(A[k][i])); A[i], A[p] = A[p], A[i]
        for k in range(n):
            if k != i: f = A[k][i]/A[i][i]; A[k] = [x-f*y for x, y in zip(A[k], A[i])]
    return [A[i][n]/A[i][i] for i in range(n)]
def lsq(X, y, s):
    k = len(X[0]); A = [[sum(r[i]*r[j]/e**2 for r, e in zip(X, s)) for j in range(k)] for i in range(k)]
    c = solve(A, [sum(r[i]*v/e**2 for r, v, e in zip(X, y, s)) for i in range(k)])
    return c, sum(((v-sum(a*b for a, b in zip(r, c)))/e)**2 for r, v, e in zip(X, y, s))
def rows(g, Ns): # design of (value at first rate, increments) for limit + sum a_i g_i(N)
    G = [[1.]+[f(N) for f in g] for N in Ns]; return [G[0]]+[[a-b for a, b in zip(G[i], G[i-1])] for i in range(1, len(Ns))]
pw = lambda b: (lambda N: N**-b)
FORMS = {'N^-1/4': [pw(.25)], 'N^-1/3': [pw(1/3)], 'N^-1/2': [pw(.5)], 'N^-1/2 log N': [lambda N: math.log(N)/math.sqrt(N)], 'N^-1/2, N^-1': [pw(.5), pw(1)],
         'N^-1/4, N^-1/2': [pw(.25), pw(.5)], 'N^-1/3, N^-2/3': [pw(1/3), pw(2/3)], 'N^-1/2 log N, N^-1/2': [lambda N: math.log(N)/math.sqrt(N), pw(.5)]}
def fits(Ns, y, s):
    out = {k: lsq(rows(g, Ns), y, s) for k, g in FORMS.items() if len(g)+1 <= len(Ns)}
    best = min(((lsq(rows([pw(b/200)], Ns), y, s), b/200) for b in range(4, 300)), key=lambda q: q[0][1]); out['free power'] = (best[0][0]+[best[1]], best[0][1]); return out
if __name__ == '__main__':
    D = read(sys.argv[1]); lo = float(sys.argv[2]) if len(sys.argv) > 2 else 10; Ns = [N for N in sorted(D) if N >= lo]
    f = lambda d, n: sum(d[0][6:-6])/(len(d[0])/2-6)/math.sqrt(n)
    V = {N: {r: f(d, N) for r, d in D[N].items()} for N in Ns}
    cols = [list(V[Ns[0]].values())]+[[V[b][r]-V[a][r] for r in V[b] if r in V[a]] for a, b in zip(Ns, Ns[1:])]
    m = [sum(c)/len(c) for c in cols]; s = [math.sqrt(sum((v-q)**2 for v in c)/(len(c)-1)/len(c)) for c, q in zip(cols, m)]
    print('rates', Ns); print('value and increments', ' '.join('%.4f(%.4f)' % q for q in zip(m, s)))
    t = 0; print('M/sqrt(N) from sums  ', ' '.join('%.4f' % (t := t+q) for q in m))
    F = fits(Ns, m, s); B = {k: [] for k in F}; rng = random.Random(1)
    for _ in range(200):
        for k, (c, x) in fits(Ns, [rng.gauss(a, b) for a, b in zip(m, s)], s).items(): B[k].append(c)
    for k, (c, x) in F.items():
        e = [math.sqrt(sum((b[i]-sum(q[i] for q in B[k])/200)**2 for b in B[k])/199) for i in range(len(c))]
        print('%-22s limit %.3f (%.3f)  others %s  chi2 %.1f on %d' % (k, c[0], e[0], ' '.join('%.3f(%.3f)' % q for q in zip(c[1:], e[1:])), x, len(Ns)-len(c)))
    if len(sys.argv) > 3: # long windows as well: average the increments that both sets have
        L = read(sys.argv[3]); W = {N: {r: f(d, N) for r, d in L[N].items()} for N in Ns if N in L}
        for i, (a, b) in enumerate([(None, Ns[0])]+list(zip(Ns, Ns[1:]))):
            if b not in W or (a and a not in W): continue
            c = list(W[b].values()) if a is None else [W[b][r]-W[a][r] for r in W[b] if r in W[a]]; q = sum(c)/len(c); e = math.sqrt(sum((v-q)**2 for v in c)/(len(c)-1)/len(c)); u, w = s[i]**-2, e**-2
            print('rate %g: windows of length 16 %.4f(%.4f), long %.4f(%.4f)' % (b, m[i], s[i], q, e)); m[i] = (u*m[i]+w*q)/(u+w); s[i] = max((u+w)**-.5, abs(m[i]-q)/2)
        t = 0; print('combined M/sqrt(N)', ' '.join('%.4f' % (t := t+q) for q in m))
        for k, (c, x) in fits(Ns, m, s).items(): print('%-22s limit %.3f  others %s  chi2 %.1f on %d' % (k, c[0], ' '.join('%.3f' % q for q in c[1:]), x, len(Ns)-len(c)))
