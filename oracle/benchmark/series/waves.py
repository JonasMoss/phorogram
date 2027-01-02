"""waves: many modes of one kind, in step with the grid of a rule or not. The number of modes moves. Card: cards/waves.md"""
from lib import *

A = .8                                                                      # the waves run from 0.2 to 1.8 in every series but `tilted` and `fading`
GOLD = (5**.5 - 1) / 2
def g(j, lo, hi): return lo + (hi - lo) * ((np.asarray(j) + 1) * GOLD % 1)       # uneven numbers between lo and hi, the same on every computer


def wave(k, phase): return Density('I', [1, 'wave', dict(k=k, a=A, phase=phase)])


def bumps(widths, heights):
    "one bump in each of the cells, which fill [0,1], on a floor of height 0.2 of the mean: f' is continuous"
    w = np.array(widths, float); w /= w.sum(); e = np.r_[0, np.cumsum(w)]; m = w * np.array(heights, float); m *= .8 / m.sum()
    return Density('I', [.2, 'uniform', {}], *[[float(m[j]), 'bump', {}, float((e[j] + e[j + 1]) / 2), float(w[j] / 2)] for j in range(len(w))])


def uneven(k): j = np.arange(k); return bumps(g(j, .5, 1.5), g(3 * j + 1, .5, 1.5))
def chirp(k): return bumps(np.geomspace(6, 1, k), np.ones(k))
def fading(k): return bumps(np.ones(k), np.geomspace(1, .1, k))
def tilted(k): return Density('I', [.5, 'wave', dict(k=k, a=A, phase=.25)], [.5, 'lines', dict(x=[0., 1.], left=[1.9, .1])])


def line(d, k):
    "bumps of uneven distance and width, under a normal or an exponential curve"
    j = np.arange(k); c = np.cumsum(g(j, .7, 1.3)); c = c - c.mean() if d == 'R' else c - c[0] + .8; s = g(5 * j + 2, .3, .6)
    h = np.exp(-(c / (.3 * k))**2 / 2) if d == 'R' else np.exp(-c / (.4 * k)); W = [.8 * float(v) for v in h * s / (h * s).sum()]
    body = [.2, 'normal', {}, 0., .3 * k] if d == 'R' else [.2, 'gamma', dict(a=1.), 0., .4 * k]
    return Density(d, body, *[[W[i], 'bump', {}, float(c[i]), float(s[i])] for i in j])


def rows():
    for k in (2, 4, 8, 16, 32): yield row(f'waves-step-{k}', 'in step', k, wave(k, 0.), 'the modes fill the cells of a dyadic grid: each cell of a coarser one holds whole waves and has the same mean and the same first moment')
    for k in (2, 4, 8, 16, 32): yield row(f'waves-shift-{k}', 'shifted by a quarter', k, wave(k, .25), 'the same waves, moved by a quarter of a wave: the cells of a dyadic grid now cut each mode in two')
    for k in (2, 4, 8, 16, 32): yield row(f'waves-odd-{k}', 'general shift', k, wave(k, PLACE), 'the same waves at a place that no grid knows')
    for k in (3, 5, 11, 23): yield row(f'waves-step-{k}', 'not dyadic', k, wave(k, 0.), 'the number of modes is not a power of two')
    for k in (4, 8, 16, 32): yield row(f'waves-uneven-{k}', 'uneven', k, uneven(k), 'no waves: bumps whose widths and heights vary up to threefold')
    for k in (4, 8, 16, 32): yield row(f'waves-chirp-{k}', 'chirp', k, chirp(k), 'bumps that get narrower from left to right, sixfold in all')
    for k in (4, 8, 16): yield row(f'waves-fading-{k}', 'fading', k, fading(k), 'bumps of one width whose height falls tenfold')
    for k in (4, 8, 16): yield row(f'waves-tilted-{k}', 'tilted', k, tilted(k), 'a wave on a steep line: a pilot can see the line and miss the wave')
    for d, s in (('H', 'half-line'), ('R', 'line')):
        for k in (4, 8, 16): yield row(f'waves-{d}-{k}', s, k, line(d, k), 'uneven bumps under ' + ('an exponential curve' if d == 'H' else 'a normal curve'))
