"""first-cut: what if the first cut shows almost nothing? Card: cards/first-cut.md
python3 series/first_cut.py prints the loss of greedy cuts that stop as soon as no cut pays (the table in the card)"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from curves import grid, cuts, V
from lib import *

SHARE = dict(bump=[.05, .1, .2, .4, .6, .8], ripple=[.06, .1, .2, .35, .5])       # what the best cut removes of the bias, over what the best two remove


def bump(c): return Density('I', [.992, 'uniform', {}], [.008, 'bump', {}, c, .03])
def ripple(c, w=.015, a=.5):
    "a triangle up and a triangle down, each of width w, on a uniform density"
    return Density('I', [1, 'lines', dict(x=[0., c - w, c - w / 2, c, c + w / 2, c + w, 1.], left=[1., 1., 1 + a, 1., 1 - a, 1., 1.])])
def valley(c): return Density('I', [1, 'lines', dict(x=[0., c, 1.], left=[1 + .96 * c, 1., 1 + .96 * (1 - c)])])
def share(m): t = Table(m); a, b = cuts(m, grid(m, t, 600), t.I(t.f**2)); return a / b


def rows():
    for fam, make, end in (('bump', bump, .97), ('ripple', ripple, .985 - 1e-9)):
        for r in SHARE[fam]:
            yield row(f'first-cut-{fam}-r{r:g}', fam, r, solve(make, share, r, .5, end, 1e-3), 'a narrow bump with eight of a thousand observations, somewhere between the middle and the end' if fam == 'bump' else 'up and down close together, so the two sides of a cut nearly agree')
    yield row('first-cut-valley', 'control', .4, solve(valley, share, .4, .5, .6, 1e-3), 'a wide valley. One cut shows little, but two cuts show only 2.5 times as much', role='control')


def stopped(m, M=3000):
    "for each n the mean loss of greedy cuts, where a bin is cut only if that lowers the mean loss"
    t = Table(m); g = tags(m, t); x = grid(m, t, M); F = m.cdf(x); out = []
    for n in NS:
        cost = lambda p, h: p / (n * h) - (1 + 1 / n) * p * p / h
        todo = [(0, len(x) - 1)]; L = g['f2']
        while todo:
            i, j = todo.pop(); k = np.arange(i + 1, j); w = cost(F[j] - F[i], x[j] - x[i]); v = cost(F[k] - F[i], x[k] - x[i]) + cost(F[j] - F[k], x[j] - x[k])
            if len(k) and v.min() < w: q = k[v.argmin()]; todo += [(i, q), (q, j)]
            else: L += w
        out.append(L)
    return np.array(out) / V(m, t, g)


if __name__ == '__main__':
    print('loss over V_n for n =', *(f'{n:.3g}' for n in NS))
    for r in rows(): m = r['density']; print(r['id'], 'place', round(m.spec[-1][3] if 'bump' in r['id'] else m.spec[0][2]['x'][-4 if 'ripple' in r['id'] else 1], 4), '|', *(f'{v:.2f}' for v in stopped(m)))
