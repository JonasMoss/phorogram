"""Second estimate of kappa: density at zero of X = (count - fitted count)/sqrt(N), from the _x.csv files.
Usage: python fit2.py folder.   p_N(a) = average density on |x|<a. Limit order: N to infinity first, then a to 0.
Errors: a rate has few blocks, so they are scaled from the error of the bin count (same windows, same order of noise)."""
import csv, glob, math, os, re, sys
from collections import defaultdict
B = defaultdict(lambda: [0., 0., defaultdict(float)])
for fn in glob.glob(os.path.join(sys.argv[1], 'n*_x.csv')):
    b = B[float(re.match(r'n([\d.]+)_', os.path.basename(fn)).group(1))]
    for k, i, v in list(csv.reader(open(fn)))[1:]:
        if k == 'time': b[0] += float(v)
        elif k == 'x': b[2][int(i)] += float(v)
        else: b[1] += float(v)
A = [1, 2, 4, 8, 12, 16, 20, 24, 32, 48]
p = lambda b, a: sum(b[2][i] for i in range(-a, a))/(.02*a)/b[0]
print('average density of X on |x|<a, and bins/sqrt(N) from the same stretches; jump size eps=1/sqrt(N)')
print('     N   length    eps  se~    bins  |'+' '.join('a=%.2f' % (a/100) for a in A))
for N in sorted(B):
    if N < 3: continue
    b = B[N]; print('%6g %8.0f  %.3f  %.4f %.4f |' % (N, b[0], N**-.5, .6/math.sqrt(b[0])*.95, b[1]/b[0]/math.sqrt(N)), ' '.join('%.4f' % p(b, a) for a in A))
print('density on a-.02<|x|<a')
S = [2, 4, 6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 50]; print('                    '+' '.join('a=%.2f' % (a/100) for a in S))
for N in sorted(B):
    if N < 3: continue
    b = B[N]; print('%6g             ' % N, ' '.join('%.4f' % (sum(b[2][i]+b[2][-1-i] for i in range(a-2, a))/.04/b[0]) for a in S))
print('average density over one jump width, |x|<eps, against the bins:  p_eps, bins/sqrt(N), difference, difference*sqrt(N)')
for N in sorted(B):
    if N < 3: continue
    b = B[N]; e = N**-.5*100; k = int(e); q = (sum(b[2][i] for i in range(-k, k))+(e-k)*(b[2][k]+b[2][-k-1]))/(.02*e)/b[0]; m = b[1]/b[0]/math.sqrt(N)
    print('%6g  %.4f  %.4f  %.4f  %.2f' % (N, q, m, m-q, (m-q)*math.sqrt(N)))
