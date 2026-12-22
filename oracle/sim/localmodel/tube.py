"""Density of X=(points-fitted count)/sqrt(N) near zero, a second estimate of kappa (mean-constant.md).
Usage: python tube.py folder.  Prints averages of the density over |x|<a, and over shells a/2<|x|<a."""
import csv, glob, os, re, sys, math
D = {}
for fn in glob.glob(os.path.join(sys.argv[1], 'n*_x.csv')):
    N = float(re.match(r'n([\d.]+)_', os.path.basename(fn)).group(1)); d = D.setdefault(N, {'x': {}, 'time': 0, 'size': {}})
    for k, i, v in list(csv.reader(open(fn)))[1:]:
        if k == 'time': d['time'] += float(v)
        else: d[k][int(i)] = d[k].get(int(i), 0)+float(v)
A = [.02, .04, .08, .16, .32, .64, 1.28]
print('average density of X on |x|<a, a =', *A, '| negative side, positive side at a=0.16')
for N in sorted(D):
    if N < 3: continue
    d = D[N]; g = lambda lo, hi: sum(d['x'].get(i, 0) for i in range(round(100*lo), round(100*hi)))/(hi-lo)/d['time']
    print('%6g ' % N, ' '.join('%.4f' % g(-a, a) for a in A), '| %.4f %.4f' % (g(-.16, 0), g(0, .16)), '| shells', ' '.join('%.4f' % ((g(-a, -a/2)+g(a/2, a))/2) for a in A[1:]))
print('sizes: share of bins with 1,2,3,4,5 and >10 observations')
for N in sorted(D):
    s = D[N]['size']; t = sum(s.values()); print('%6g ' % N, ' '.join('%.4f' % (s.get(k, 0)/t) for k in range(1, 6)), '%.4f' % (sum(v for k, v in s.items() if k > 10)/t))
