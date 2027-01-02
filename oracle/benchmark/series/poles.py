"""poles: how the loss of every kind of bins depends on the order of a pole. Card: cards/poles.md
spike() and match() serve roughness.py and place.py too"""
from scipy.optimize import brentq
from lib import *
from curves import NS, grid, best_partition

LEVEL = .005              # V_n at n = 10^4 in all matched arms. For the line below alone it is 0.00165
WIDE = .25                # the spikes end, without a jump, at this distance
END = [.05, .1, .15, .2, .25, .3, .35, .4, .45]
GOLD = (5**.5 - 1) / 2
IN = [.05, .15, .2, .25, .35, .45]


def V4(m):
    "V_n at n = 10^4, on a coarse grid (error about 0.1 percent)"
    t = Table(m); return best_partition(m, grid(m, t, 2000), 1e4, t.I(t.f**2))


def match(make, lo=1e-3, hi=1., level=LEVEL):
    "the density make(w) with V_n = level at n = 10^4"
    g = lambda u: np.log(V4(make(float(np.exp(u)))) / level)
    return make(float(np.exp(brentq(g, np.log(lo), np.log(hi), xtol=5e-4))))


def spike(e, w, sides, c=PLACE, s=WIDE):
    "mass w in a spike at c, like 1 - d^e for e > 0 and d^e - 1 for e < 0, at distance s d from c. The rest is the line from 1/2 to 3/2"
    k, a = ('cusp', dict(e=e)) if e > 0 else ('pole', dict(b=-e))
    return Density('I', [1 - w] + ramp()[1:], *([w / sides, k, a, c, s, f] for f in (False, True)[:sides]))



def spikes(places, orders, masses, width):
    "two-sided poles, each of them as wide as `width`, on the line from 1/2 to 3/2"
    S = sum(masses); return Density('I', [1 - S] + ramp()[1:], *([m / 2, 'pole', dict(b=b), float(c), float(width), f] for c, b, m in zip(places, orders, masses) for f in (False, True)))
def several(orders, w):
    "poles at uneven places, with equal shares of the mass w"
    k = len(orders); return spikes((np.arange(k) + .3 + .4 * ((np.arange(k) + 1) * GOLD % 1)) / k, orders, [w / k] * k, .28 / k)
def pair(d, w): return spikes([PLACE - d, PLACE], [.2, .2], [.4 * w, .6 * w], .25)
GAMMA = dict(a=.75)
def on_line(k): c = 6 * (np.arange(k) + .3 * (np.arange(k) * GOLD % 1)); return Density('R', [.3, 'normal', {}, float(c.mean()), 2. * k], *[[.7 / (2 * k), 'gamma', GAMMA, float(x), float(s), f] for x, s in zip(c, 1 + (np.arange(k) * GOLD % 1)) for f in (False, True)])
def on_half(k): c = 5 * (np.arange(1, k) + .3 * (np.arange(1, k) * GOLD % 1)); return Density('H', [1., 'gamma', GAMMA, 0., 3.], *[[.5 / k, 'gamma', GAMMA, float(x), .8] for x in c])


def rows():
    for b in END: yield row(f'pole-end-{b:g}', 'end', b, Density('I', [1, 'purepole', dict(b=b)]), f'the pure power x^-{b:g}, for which Theorem 8.3 gives the rates of all bins')
    for b in IN:
        yield row(f'pole-one-{b:g}', 'one side', b, match(lambda w: spike(-b, w, 1, SIDE)), f'order {b:g} on one side: a bin over the pole mixes the peak with the low side')
        yield row(f'pole-two-{b:g}', 'two sides', b, match(lambda w: spike(-b, w, 2)), f'order {b:g} on both sides: one bin can reach over the pole')
    for k in (2, 3, 5, 8): yield row(f'poles-{k}', 'several', k, match(lambda w: several([.2] * k, w)), f'{k} poles of order 0.2, each a spike with two sides: a tree has to cut finely at every one')
    for o in ((.05, .35), (.1, .2, .3), (.05, .1, .2, .3, .4)): yield row(f'poles-mixed-{len(o)}', 'several orders', len(o), match(lambda w: several(o, w)), 'poles of the orders ' + ', '.join(f'{b:g}' for b in o) + ' in one density: the strongest one sets the rate')
    for b in (.1, .2, .3, .4): yield row(f'poles-ends-{b:g}', 'both ends', b, Density('I', [.5, 'purepole', dict(b=b)], [.5, 'purepole', dict(b=b), 1., 1., True]), f'the order {b:g} at 0 and at 1: shaped like a U')
    for d in (.3, .1, .03, .01): yield row(f'poles-near-{d:g}', 'two poles', d, match(lambda w: pair(d, w)), f'two poles of order 0.2 at distance {d:g}: a coarse view sees one')
    for k in (1, 2, 4): yield row(f'poles-R-{k}', 'on the line', k, on_line(k), f'{k} gamma curves of shape 0.75 with two sides: poles of order 0.25 on the line')
    for k in (1, 2, 4): yield row(f'poles-H-{k}', 'on the half-line', k, on_half(k), 'a pole of order 0.25 at 0' + (f' and {k - 1} more inside' if k > 1 else ''))
    yield use('spike-4', 'two sides', 0, role='control'); yield use('saw', 'one side', 0, role='control')
