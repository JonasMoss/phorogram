"""poles: how the loss of every kind of bins depends on the order of a pole. Card: cards/poles.md
spike() and match() serve roughness.py and place.py too"""
from scipy.optimize import brentq
from lib import *
from curves import NS, grid, best_partition

LEVEL = .005              # V_n at n = 10^4 in all matched arms. For the line below alone it is 0.00165
WIDE = .25                # the spikes end, without a jump, at this distance
END = [.05, .1, .15, .2, .25, .3, .35, .4, .45]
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


def rows():
    for b in END: yield row(f'pole-end-{b:g}', 'end', b, Density('I', [1, 'purepole', dict(b=b)]), f'the pure power x^-{b:g}, for which Theorem 8.3 gives the rates of all bins')
    for b in IN:
        yield row(f'pole-one-{b:g}', 'one side', b, match(lambda w: spike(-b, w, 1, SIDE)), f'order {b:g} on one side: a bin over the pole mixes the peak with the low side')
        yield row(f'pole-two-{b:g}', 'two sides', b, match(lambda w: spike(-b, w, 2)), f'order {b:g} on both sides: one bin can reach over the pole')
    yield use('spike-4', 'two sides', 0, role='control'); yield use('saw', 'one side', 0, role='control')
