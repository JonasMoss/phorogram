"""modes: clear modes with deep valleys. Their number, or the depth of the valley, moves. Card: cards/modes.md"""
from lib import *
from waves import g


def clear(k, widths, weights, floor=.1):
    "k bumps with gaps between them on a low floor. The gaps are uneven and take a third of [0,1]"
    w = np.array(widths, float); w *= 2 / 3 / w.sum(); gap = g(np.arange(k + 1), .5, 1.5); gap *= 1 / 3 / gap.sum(); a = np.cumsum(gap[:-1]) + np.r_[0, np.cumsum(w)[:-1]]
    m = np.array(weights, float); m *= (1 - floor) / m.sum()
    return Density('I', *([[floor, 'uniform', {}]] if floor else []), *[[float(m[j]), 'bump', {}, float(a[j] + w[j] / 2), float(w[j] / 2)] for j in range(k)])


def spread(k, r, step=2):
    "k numbers from 1 to r, evenly spread in logarithm, in a mixed order"
    z = np.geomspace(1, r, k); return z[np.argsort(np.argsort(g(step * np.arange(k), 0, 1)))]


def normals(k):
    s = spread(k, 6); c = np.r_[0, np.cumsum(g(np.arange(k - 1), 2.6, 3.8) * (s[1:] + s[:-1]))]
    return Density('R', *[[float(a), 'normal', {}, float(x), float(v)] for a, x, v in zip(spread(k, 4, 3), c, s)])
def gammas(k): return Density('H', *[[1 / k, 'gamma', dict(a=40.), 0., float(1.8**j / 40)] for j in range(k)])


def rows():
    for k in (2, 3, 5, 8, 13, 21): yield row(f'modes-equal-{k}', 'equal', k, clear(k, np.ones(k), np.ones(k)), 'equal bumps with gaps: the valleys are at 0.1')
    for k in (2, 3, 5, 8, 13): yield row(f'modes-widths-{k}', 'widths', k, clear(k, spread(k, 10), np.ones(k)), 'modes of equal mass whose widths vary tenfold, so their heights do too')
    for k in (2, 3, 5, 8, 13): yield row(f'modes-masses-{k}', 'masses', k, clear(k, np.ones(k), spread(k, 10)), 'modes of equal width whose masses vary tenfold: the faint ones are easy to miss')
    for v in (0., .05, .2, .5, .8): yield row(f'modes-floor-{v:g}', 'valley', v, clear(3, [1, .5, 1.5], [1, .7, 1.2], v), 'three unequal modes, and a floor with this share of the mass')
    for k in (2, 3, 5, 8): yield row(f'modes-R-{k}', 'line', k, normals(k), 'normal modes, clearly apart, with unequal masses and widths')
    for k in (2, 3, 5): yield row(f'modes-H-{k}', 'half-line', k, gammas(k), 'gamma modes whose widths grow with their places, as for lengths of time')
