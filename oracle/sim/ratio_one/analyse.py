# usage: python3 analyse.py out_64 out_128 ...   output of ./limit L 1 reps seed 20 0 L^2/4 (file name ends in _L)
# Jump of the density of knots at price zero, and median reduced cost per unit of l.
import sys, numpy as np
B = [.0125, .025, .05, .1, .2, .4, .8]
for f in sys.argv[1:]:
    L = float(f.split('_')[-1])
    R = np.array([r for r in ([float(x) for x in l.split()] for l in open(f)) if len(r) > 100])
    M = R[:, 35:].reshape(len(R), 7, 16)
    ok = (R[:, 3] < 1e17) & (M[:, 3].min(1) > 0)      # drops samples where the pruned program found no chain
    d = (M[ok, 4] - M[ok, 3]) / (L / 2); n = len(d); n0 = d[:, 0].mean()
    row = []
    for i in range(1, 8):
        s = d[:, 7 + i] - d[:, i]
        row.append('%.4f (%.4f)' % (s.mean() / n0, s.std() / n**.5 / n0))
    print('| %d | %d of %d | %.3f (%.3f) | ' % (L, n, len(R), n0, d[:, 0].std() / n**.5) + ' | '.join(row[:6]) + ' |  median cost/L %.2f' % np.median(R[:, 3] / L))
