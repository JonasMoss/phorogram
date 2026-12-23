# Tables for the local law from the output of gain.cpp (see run_gain.sh). Errors in brackets: one
# standard error over paths, for ratios of means by the delta method.
import glob, os, sys
import numpy as np
D = {}
for f in sorted(glob.glob(sys.argv[1] + '/g_*.txt')):
    r, seed, e, N = os.path.basename(f)[2:-4].split('_'); d = D.setdefault((float(e), int(N), int(r)), {})
    for l in open(f):
        a = l.split()
        if a[0] == 'P': d.setdefault((seed, a[1]), {})['P'] = np.array(a[2:], float)
        else: d[(seed, a[1])].setdefault('K', np.zeros((2, 3, 10, 4)))[int(a[2]), int(a[3]), int(a[4])] = np.array(a[5:], float)
def ms(x): return x.mean(), x.std(ddof=1) / len(x)**.5
def ratio(a, b):
    if b.mean() == 0: return np.nan, np.nan
    q = a.mean() / b.mean(); return q, (a - q * b).std(ddof=1) / len(a)**.5 / b.mean()
def s(t): return '%.4f (%.4f)' % t if t[0] == t[0] else '-'
g2 = 0.24132
for (e, N, r), d in sorted(D.items()):
    d = [x for x in d.values() if 'K' in x]; P = np.array([x['P'] for x in d]); K = np.array([x['K'] for x in d])
    sd = (.5 / r)**.5; V0, Vh, V1, G, b0, bh, b1 = P.T
    print('\n==== e = %g, r = %d, windows of %d cells, total length %d' % (e, r, N, 50 * len(d)))
    A0, A1 = K[:, 0, 0, :, 2].sum(1) / sd, K[:, 1, 0, :, 2].sum(1) / sd
    print('In units of sqrt(delta), per unit length (multiply by 0.7071 for D):')
    b = (b0 + 4 * bh + b1) / 6
    for name, x in (('D: V(coarse) - V(fine)', (V1 - V0) / sd), ('  first half, 2 (V(half) - V(fine))', 2 * (Vh - V0) / sd),
                    ('  second half, 2 (V(coarse) - V(half))', 2 * (V1 - Vh) / sd),
                    ('single windows, reoptimized, at the fine chain', G / sd),
                    ('single knots, rest fixed, at the fine chain (loss)', A0), ('single knots, rest fixed, at the coarse chain (gain)', A1)):
        print('  %-54s %s   ratio to 2 gamma_2 beta: %s' % (name, s(ms(x)), s(ratio(x, 2 * g2 * b))))
    print('  %-54s %s, %s, %s' % ('beta: fine, half, coarse', s(ms(b0)), s(ms(bh)), s(ms(b1))))
    print('  ratios to D: reoptimized %s, loss %s, gain %s, mean of loss and gain %s' % tuple(s(ratio(x, (V1 - V0) / sd)) for x in (G / sd, A0, A1, (A0 + A1) / 2)))
    for u, name in enumerate(('shorter bin / sqrt(delta)', 'shorter bin / delta', 'shorter bin * |kink| / sqrt(delta)')):
        print(' ratios to 2 sqrt(delta) sum|kink|, to compare with gamma_2 = 0.2413; B = ' + name)
        print('  loss: fine chain, rest fixed; reopt: fine chain, window coarse, all reoptimized; gain: coarse chain, rest fixed;')
        print('  mean: (loss + gain) / (kinks of both chains)')
        for cum in (1, 0):
            print('  %5s | %-15s %-15s %-15s %-15s %-15s %-15s' % ('n>=B' if cum else 'B..2B', 'kinks fine', 'loss', 'reopt', 'kinks coarse', 'gain', 'mean'))
            for m in range(10):
                x = K[:, :, u, m:].sum(2) if cum else K[:, :, u, m]
                kf, kc, lo, re, ga = x[:, 0, 1], x[:, 1, 1], x[:, 0, 2] / (2 * sd), x[:, 0, 3] / (2 * sd), x[:, 1, 2] / (2 * sd)
                if kf.mean() < .002: continue
                print('  %5d | %-15s %-15s %-15s %-15s %-15s %-15s' % ((2**m if m else 0,) + tuple(s(t) for t in
                    (ms(kf), ratio(lo, kf), ratio(re, kf), ms(kc), ratio(ga, kc), ratio(lo + ga, kf + kc)))))
print('\n==== long bins, r = 1024 and 4096 together (weights 1/error^2), windows of 16 cells')
for e in sorted({k[0] for k in D}):
    for u, name in ((0, 'shorter bin / sqrt(delta)'), (2, 'shorter bin * |kink| / sqrt(delta)')):
        print(' e = %g, B = %s' % (e, name))
        print('  %5s | %-15s %-15s %-15s %-15s' % ('n>=B', 'loss', 'reopt', 'gain', 'mean'))
        for m in range(1, 6):
            o = []
            for w in range(4):
                t = []
                for r in (1024, 4096):
                    if (e, 16, r) not in D: continue
                    K = np.array([x['K'] for x in D[(e, 16, r)].values() if 'K' in x]); x = K[:, :, u, m:].sum(2); sd = 2 * (.5 / r)**.5
                    t.append([ratio(x[:, 0, 2] / sd, x[:, 0, 1]), ratio(x[:, 0, 3] / sd, x[:, 0, 1]), ratio(x[:, 1, 2] / sd, x[:, 1, 1]),
                              ratio((x[:, 0, 2] + x[:, 1, 2]) / sd, x[:, 0, 1] + x[:, 1, 1])][w])
                W = [1 / b**2 for a, b in t]; o.append((sum(a * z for (a, b), z in zip(t, W)) / sum(W), sum(W)**-.5))
            print('  %5d | ' % 2**m + ' '.join('%-15s' % s(t) for t in o))
