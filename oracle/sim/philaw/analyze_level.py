# Tables for result_level.txt from the output of level.cpp. Usage: analyze_level.py outdir
# Every ratio is a ratio of means over paths, with the error of the delta method.
import sys, os, collections
import numpy as np
O = sys.argv[1]; g2 = 0.24132
def load(f):
    d = collections.defaultdict(list)
    for l in open(f):
        w = l.split(); S, N = int(w[2]), int(w[3])
        if w[0] == 'J': d['J', S, N, int(w[4]), w[5], float(w[6])].append(float(w[7]))
        if w[0] == 'K': d['K', S, N, w[4], float(w[5])].append(float(w[6])); d['O', S, N, w[4], float(w[5])].append(float(w[7]))
        if w[0] == 'G': d['G', S, N].append(float(w[4]))
    return {k: np.array(v) for k, v in d.items()}
def ratio(a, b, c=1):
    if b.mean() == 0: return '     -     '
    r = a.mean() / b.mean(); s = np.std(a - r * b, ddof=1) / len(a)**.5 / b.mean()
    return '%5.3f(%s)' % (r * c, ('%.3f' % (s * c))[1:] if s * c < 1 else '%.1f' % (s * c))
Rs = [256, 512, 1024, 2048, 4096, 8192]; T = {0: 'T empty', 1: 'T full'}
D = {(e, R): load('%s/a_%s_%d.txt' % (O, e, R)) for e in ('0.05', '0.2') for R in Rs if os.path.exists('%s/a_%s_%d.txt' % (O, e, R))}
print('Table 1. 2 sum_c J_c / (beta l) with exact line costs. Class: shorter bin at least the given length, on both sides.')
print('s is the cut: (kink - s)^+ on both sides.')
for S in (0, 1):
    for e in ('0.05', '0.2'):
        print('\n%s, e = %s' % (T[S], e)); print(' N  class  s    ' + ''.join('  1/d=%-6d' % R for R in Rs))
        for N in (4, 16, 64):
            for c, s in (('0', 0.), ('0', .1), ('0', .2), ('16r', 0.), ('32r', 0.), ('32r', .1), ('0.4', 0.)):
                print('%2d  %-4s  %.1f  ' % (N, c, s) + ' '.join(ratio(D[e, R]['J', S, N, 0, c, s], D[e, R]['K', S, N, c, s]) if (e, R) in D else ' ' * 11 for R in Rs))
print('\nTable 2. beta (all kinks), and the share of the kinks at knots that are not at a multiple of N')
for S in (0, 1):
    for e in ('0.05', '0.2'):
        for R in Rs:
            if (e, R) not in D: continue
            d = D[e, R]; k = d['K', S, 4, '0', 0.]
            print('%-8s e %-4s 1/d %5d paths %3d  beta %.4f (%.4f)  share, N = 4, 16, 64: %s' % (T[S], e, R, len(k), k.mean(), k.std(ddof=1) / len(k)**.5, ' '.join(ratio(d['O', S, N, '0', 0.], k) for N in (4, 16, 64))))
print('\nTable 3. A = sum of the changes / (4 gamma_2 sqrt(delta) sum J_c) and B = sum of the changes / (2 gamma_2 sqrt(delta) beta l)')
for S in (0, 1):
    for e in ('0.05', '0.2'):
        print('\n%s, e = %s' % (T[S], e)); print(' N       ' + ''.join('  1/d=%-6d' % R for R in Rs))
        for N in (4, 16, 64):
            for nm in 'AB':
                print('%2d   %s   ' % (N, nm) + ' '.join(ratio(D[e, R]['G', S, N], D[e, R]['J', S, N, 0, '0', 0.] if nm == 'A' else D[e, R]['K', S, N, '0', 0.], R**.5 / 2 / g2) if (e, R) in D else ' ' * 11 for R in Rs))
print('\nTable 3b. (sum of the changes - 4 gamma_2 sqrt(delta) sum J_c) / (sqrt(delta) l), to be compared with x in window_sums')
for S in (0, 1):
    for e in ('0.05', '0.2'):
        for N in (4, 16, 64):
            z = [D[e, R]['G', S, N] * R**.5 - 2 * g2 * D[e, R]['J', S, N, 0, '0', 0.] for R in Rs if (e, R) in D]
            print('%-8s e %-4s N %2d  ' % (T[S], e, N) + ' '.join('%7.4f(%.4f)' % (x.mean(), x.std(ddof=1) / len(x)**.5) for x in z))
print('\nTable 1b. sum of J_c for T full / sum of J_c for T empty, same paths (all lengths), and beta(T full) / beta(T empty)')
for e in ('0.05', '0.2'):
    for s in (0., .1):
        for N in (4, 16, 64): print('e %-4s s %.1f  N %2d   ' % (e, s, N) + ' '.join(ratio(D[e, R]['J', 1, N, 0, '0', s], D[e, R]['J', 0, N, 0, '0', s]) for R in Rs if (e, R) in D))
        print('e %-4s s %.1f  beta   ' % (e, s) + ' '.join(ratio(D[e, R]['K', 1, 4, '0', s], D[e, R]['K', 0, 4, '0', s]) for R in Rs if (e, R) in D))
print('\nTable 4. 2 sum_c J_c / (kinks of the chain with both bins at least rho/2) for the literal lines of lineCost, few paths')
for e in ('0.05', '0.2'):
    print('\nT empty, e = %s' % e); print(' N  rho/2  ' + ''.join('     1/d=%-6d' % R for R in (256, 1024, 4096, 8192, 32768)))
    for N in (4, 16, 64):
        for me, c in ((1, '0.1'), (2, '0.2'), (3, '0.4')):
            o = []
            for R in (256, 1024, 4096, 8192, 32768):
                f = '%s/b_%s_%d.txt' % (O, e, R)
                if os.path.exists(f): d = load(f); o.append('%14s' % ratio(d['J', 0, N, me, '0', 0.], d['K', 0, N, c, 0.]))
            print('%2d  %s   ' % (N, c) + ' '.join(o))
