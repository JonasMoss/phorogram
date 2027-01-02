"""place: copies that differ only in the place of one rough point. Card: cards/place.md"""
from lib import *
from jumps import battlement, SUM
from poles import match, spike
from scipy.optimize import brentq

BETA = .3


def rows():
    off = lambda n: 1 / (n * SUM**2)          # a cut at 1/2 then misses the jump by a squared bias of about 1/n, the price of one bin
    for name, v, c, why in (('half', '1/2', .5, 'dyadic: trees and even numbers of equal bins hit the jump'),
                            ('near3', '1/2 + 1/640', .5 + off(1e3), 'beside 1/2: a cut at 1/2 is good enough only up to n = 10^3'),
                            ('near5', '1/2 + 1/64000', .5 + off(1e5), 'beside 1/2: a cut at 1/2 is good enough only up to n = 10^5'),
                            ('third', '1/3', 1 / 3, 'equal bins hit the jump, and halving never does')):
        for fam, b in (('line', 1.), ('flat', 0.)):
            yield row(f'place-{fam}-{name}', f'jump, {fam}', v, battlement([c], SUM, b), why, role='control' if name == 'half' else 'series')
    for fam in ('line', 'flat'): yield use(f'jumps-{fam}-1', f'jump, {fam}', '2^-.5')

    m = match(lambda w: spike(-BETA, w, 1, .5)); w = m.w[1]; P = lambda c: spike(-BETA, w, 1, c)
    gap = lambda p: .25 * np.exp(brentq(lambda u: np.log(w * m.base[1].cdf(np.exp(u)) / p), -60, 0))       # the distance from the pole that holds the mass p
    yield row('place-pole-half', 'pole', '1/2', m, 'a dyadic pole: no tree mixes the peak with the low side', role='control')
    for k in (2, 4, 6): yield row(f'place-pole-left{k}', 'pole', f'left of 1/2 by {gap(10.**-k):.2g}', P(.5 - gap(10.**-k)), f'the top of the pole is cut off by 1/2, and holds one expected observation at n = 10^{k}')
    yield row('place-pole-right4', 'pole', f'right of 1/2 by {gap(1e-4):.2g}', P(.5 + gap(1e-4)), 'the mirror image of left4: here the cut at 1/2 only adds a short piece of the low side')
    yield row('place-pole-third', 'pole', '1/3', P(1 / 3), 'rational, and never hit by halving. Theorem 11 covers it')
    yield row('place-pole-root', 'pole', '2^-.5', P(PLACE), 'irrational up to rounding: Theorem 11 is not known there')
