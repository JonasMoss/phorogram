"""Tables of ../../notes/string-budget.md from local.txt and sample.txt. Run: python3 report.py > report.txt"""
import numpy as np
from collections import defaultdict
G, C = 0.6641287, 0.2199          # the string (known) and the free optimum (../../notes/constant-c.md)
D = defaultdict(dict)             # (r, kind, s) -> seed -> bins, bias, noise
for l in open('local.txt'):
    a = l.split(); r = int(a[0])
    if a[1] == 'string': D[r, 'string', 0.][int(a[2])] = [float(z) for z in a[3:]]
    else: D[r, a[1], float(a[3])][int(a[2])] = [float(z) for z in a[4:]]
def arr(r, kind, s, seeds): return np.array([D[r, kind, s][i] for i in seeds])
def ms(x): x = np.asarray(x); return x.mean(), x.std(ddof=1) / len(x) ** .5
A, B6 = range(1, 61), range(1, 7)
S = arr(64, 'string', 0., A)
print('String, 60 paths of length 1000, 4096 points per unit (standard error)')
for name, x, ex in (('bins', S[:, 0], 2 * G), ('bias', S[:, 1], G / 3), ('noise', S[:, 2], 2 * G / 3), ('cost', S[:, 1] + S[:, 2], G)):
    print('  %-6s %.4f (%.4f)   exact %.4f' % ((name,) + ms(x) + (ex,)))
print('  share of bins shorter than 0.1: %.3f, 0.3: %.3f' % (S[:, 4].mean(), S[:, 5].mean()))
print('Best partition among the vertices of the string: price, bins, bias, noise, cost, string minus this (se)')
sc = S[:, 1] + S[:, 2]
for s in (0., .02, .1, .3):
    M = arr(64, 'merge', s, A); c = M[:, 1] + M[:, 2]
    print('  %-5g %.3f %.4f %.4f %.4f   %.4f (%.4f)' % ((s,) + tuple(M.mean(0)) + (c.mean(),) + ms(sc - c)))
F = arr(64, 'best', 0., A); free = F[:, 1] + F[:, 2]
print('Best partition, 64 cells: cost at price 0 %.4f (%.4f)' % ms(free))
def drops(s, col):                # loss by cells 64 -> 128 -> 256 on six paths, and the rest by a geometric tail
    m = [col(arr(r, 'best', s, B6)).mean() for r in (64, 128, 256)]; a, b = m[0] - m[1], m[1] - m[2]
    return a + b + b * min(b / a if a else 0, .6) / (1 - min(b / a if a else 0, .6))
P = lambda s: (lambda v: v[:, 1] + v[:, 2] + s * v[:, 0])
d0 = drops(0., P(0.)); print('  mesh correction at price 0: %.4f, corrected cost %.4f' % (d0, free.mean() - d0))
print('Trade-off curve: price s, bins r, cost E(r) = C + excess, excess (se), and by scaling bias P/3, noise E - P/3')
R, E = [], []
prices = (.003, .01, .02, .03, .04, .1, .3, 1., 2., 2.5, 3.)
for s in prices:
    v = arr(64, 'best', s, A); r = v[:, 0].mean() - drops(s, lambda v: v[:, 0])
    p = P(s)(v) - free; pc = p.mean() - drops(s, P(s)) + d0; e = pc - s * r; se = ms(v[:, 1] + v[:, 2] - free)[1]
    R.append(r); E.append(e); print('  %-5g %.3f  %.4f  %.4f (%.4f)   %.4f %.4f' % (s, r, C + e, e, se, (C + pc) / 3, C + e - (C + pc) / 3))
R, E = np.array(R), np.array(E); L = np.log
s1 = np.exp(np.interp(-L(2 * G), -L(R), L(prices))); e1 = np.interp(-2 * G, -R, E)
print('At the density of the string, r = %.4f: price %.4f, excess %.4f, cost %.4f' % (2 * G, s1, e1, C + e1))
print('  share of G - C lost by few bins: %.3f' % (e1 / (G - C)))
r2 = np.interp(G - C, E, R); print('Density at which the best partition costs G: %.4f, ratio %.2f' % (r2, 2 * G / r2))
print('Samples from 1/2 + x. Losses times n^(2/3)/J. H = integral of theta = 1.0206')
H = lambda a, b: 1.5 * ((b + .5) ** (2 / 3) - (a + .5) ** (2 / 3))
Q = defaultdict(list)
for l in open('sample.txt'): a = [float(z) for z in l.split()]; Q[a[0], a[1]].append(a[2:])
for (n, c), v in sorted(Q.items()):
    v = np.array(v); T = n ** (1 / 3); q = (2 * c / n ** .5) ** .5; f = lambda j: '%.3f (%.3f)' % ms(v[:, j])
    print(' n=%d tube %gn^-1/2, %d samples' % (n, c, len(v)))
    print('   bins %s, limit %.1f, without the two end stretches %.1f; midpoint in [.2,.8] %s, limit %.1f' % (f(1), 2 * G * T * H(0, 1), 2 * G * T * H(q, 1 - q), f(3), 2 * G * T * H(.2, .8)))
    print('   string: loss %s bias %s, sum of heights/(2n) %s, left half %.3f' % (f(4), f(5), f(6), v[:, 2].mean() / v[:, 1].mean()))
    if v.shape[1] > 7:
        print('   best with as many bins: loss %s bias %s left half %.3f; any number %s' % (f(7), f(9), v[:, 8].mean() / v[:, 1].mean(), f(10)))
        print('   difference to any number %s, curve at this many bins %.3f; least number of bins that beats the string %s' % (
            '%.3f (%.3f)' % ms(v[:, 7] - v[:, 10]), np.interp(-v[:, 1].mean() / T / H(0, 1), -R, E), f(11)))
