# Tables for Lemma 9 of notes/phi-law-finite.md from the output of chain.cpp (see run.sh).
# Usage: python3 analyze.py directory > result.txt. Errors in brackets are standard errors over paths.
import glob, os, sys
import numpy as np
D = sys.argv[1]; T = 50; EFF = T - 6
V = {}; C = {}; P = {}
for f in sorted(glob.glob(D + '/v_*.txt')):
    r0, seed, e = os.path.basename(f)[2:-4].split('_')
    for l in open(f):
        _, q, r, _, F, m, tv, *sh = l.split()
        V[(float(e), int(r), int(seed), int(q))] = (float(F), float(m), float(tv)) + tuple(map(float, sh))
for f in sorted(glob.glob(D + '/c_*.txt')):
    r0, seed, e = os.path.basename(f)[2:-4].split('_')
    if os.path.getsize(f) == 0: continue
    A = np.loadtxt(f, ndmin=2)
    for r in np.unique(A[:, 0]):
        B = A[A[:, 0] == r]
        for q in np.unique(B[:, 1]): C[(float(e), int(r), int(seed), int(q))] = B[B[:, 1] == q]
def ms(x):
    x = np.asarray(x, float); return x.mean(), x.std(ddof=1) / np.sqrt(len(x))
def rows(e, r): return sorted(k for k in V if k[0] == e and k[1] == r)
def freq(e, r, rho, d0, sig, kind='all'):
    y = []
    for k in rows(e, r):
        A = C.get(k); n = 0
        if A is not None:
            m = (A[:, 2] == rho) & (A[:, 3] <= d0 + 1e-9) & (abs(A[:, 4]) <= sig)
            if kind != 'all':
                a, b = A[:, 6] > .5, A[:, 7] > .5
                m &= (a == b) if kind == 'same' else (a != b)
            n = m.sum()
        y.append(n / EFF)
    return ms(y)
def cell(t): return '%.4f(%02.0f)' % (t[0], 1e4 * t[1])
g2 = 0.24132
for e in sorted({k[0] for k in V}):
    R = sorted({k[1] for k in V if k[0] == e})
    print('\n==== e = %g' % e)
    print('\nD(r) = sqrt(r)(phi(r)-phi(2r)) on common paths; prediction of Proposition 4 with beta = mean of')
    print('beta(r) and beta(2r): 2 sqrt(1/2) gamma_2 beta = %.4f beta' % (2 * .5**.5 * g2))
    print('%6s %6s %16s %14s %16s %16s %8s' % ('r', 'length', 'cost', 'bins', 'beta(r)', 'D(r)', 'pred.'))
    for r in R:
        K = rows(e, r); c = ms([V[k][0] for k in K]); b = ms([V[k][1] for k in K]); t = ms([V[k][2] for k in K])
        K2 = [k for k in K if (e, 2 * r) + k[2:] in V]; s = ''
        if len(K2) > 2:
            d = ms([r**.5 * (V[k][0] - V[(e, 2 * r) + k[2:]][0]) for k in K2])
            be = np.mean([(V[k][2] + V[(e, 2 * r) + k[2:]][2]) / 2 for k in K2])
            s = '%.4f (%.4f)  %.4f' % (d + (2 * .5**.5 * g2 * be,))
        print('%6d %6d %.5f (%.5f) %.3f (%.3f) %.4f (%.4f) %s' % ((r, T * len(K)) + c + b + t + (s,)))
    print('\nM(rho0) of Corollary 10: sum of |kink| over knots with a bin shorter than rho0, per unit length')
    print('%6s ' % 'r' + ''.join('%13s' % ('1/%d' % 2**u) for u in range(2, 9)))
    for r in R: print('%6d ' % r + ''.join('%13s' % cell(ms([V[k][u + 1] for k in rows(e, r)])) for u in range(2, 9)))
    print('\nisolated clusters with at least two knots and size at most B/sqrt(r), any net kink, per unit length')
    for rho in (.1, .2, .4):
        print('%6s ' % 'r' + ''.join('%13s' % ('B=%d' % b) for b in (2, 4, 8, 16)) + '   rho = %g' % rho)
        for r in R:
            print('%6d ' % r + ''.join('%13s' % cell(ms([((C[k][:, 2] == rho) & (C[k][:, 5] >= 2) & (C[k][:, 3] <= b / r**.5 + 1e-9)).sum() / EFF
                if k in C else 0 for k in rows(e, r)])) for b in (2, 4, 8, 16)))
    for rho in (.1, .2, .4):
        for kind in ('all', 'same', 'opposite'):
            for name, dd in (('d0 = sigma^2', lambda s, r: s * s), ('d0 = r^(-1/4)', lambda s, r: r**-.25),
                             ('d0 = 1/64', lambda s, r: 1 / 64), ('d0 = 1/16', lambda s, r: 1 / 16),
                             ('size 0 (single knots)', lambda s, r: 0)):
                if kind != 'all' and name != 'd0 = sigma^2': continue
                S = [2.0**-k for k in range(1, 8)]
                print('\nrho = %g, %s signs, %s: clusters per unit length with |net kink| <= sigma (error in 1e-4)' % (rho, kind, name))
                print('%6s ' % 'r' + ''.join('%13s' % ('1/%d' % (1 / s)) for s in S))
                for r in R: print('%6d ' % r + ''.join('%13s' % cell(freq(e, r, rho, dd(s, r), s, kind)) for s in S))
for e in sorted({k[0] for k in V}):
    R = sorted({k[1] for k in V if k[0] == e})
    for rho in (.1, .2, .4):
        for sig in (1 / 16, 1 / 64):
            Q = [4, 16, 64, 256, 1024, 4096]
            print('\ne = %g, rho = %g, |net kink| <= 1/%d: clusters per unit length with size <= d0 (error in 1e-4)' % (e, rho, 1 / sig))
            print('%6s ' % 'r' + ''.join('%13s' % ('1/%d' % q) for q in Q) + '%13s' % '0')
            for r in R: print('%6d ' % r + ''.join('%13s' % cell(freq(e, r, rho, d, sig)) for d in [1 / q for q in Q] + [0]))
print('\n==== power of sigma: weighted fit of log(frequency) = a + p log(sigma), d0 = sigma^2')
print('(errors of the fit ignore the correlation between different sigma of one run, so they are too small)')
print('"largest" is the largest frequency over all meshes at each sigma')
S = [2.0**-k for k in range(1, 8)]
for e in sorted({k[0] for k in V}):
    R = sorted({k[1] for k in V if k[0] == e})
    for rho in (.1, .2, .4):
        for kind in ('all', 'same', 'opposite'):
            T_ = {r: [freq(e, r, rho, s * s, s, kind) for s in S] for r in R}
            big = [max((T_[r][i] for r in R), key=lambda t: t[0]) for i in range(len(S))]
            out = []
            for name, t in [('largest', big)] + [(str(r), T_[r]) for r in R if r >= 16384]:
                for lo, hi in ((0, 4), (3, 7)):
                    x = np.log(S[lo:hi]); y = np.array([a for a, _ in t[lo:hi]]); s = np.array([max(b, 1e-6) for _, b in t[lo:hi]])
                    if (y <= 0).any(): out.append('%s none' % name); continue
                    w = (y / s)**2; X = np.c_[np.ones(len(x)), x]; H = np.linalg.inv(X.T @ (w[:, None] * X))
                    p = H @ (X.T @ (w * np.log(y))); out.append('%s 1/%d..1/%d: %.2f(%.2f)' % (name, 1 / S[lo], 1 / S[hi - 1], p[1], H[1, 1]**.5))
            print('e %g rho %g %-8s ' % (e, rho, kind) + '; '.join(out))
