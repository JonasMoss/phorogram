"""equal-choice: choosing the number of equal bins. u moves for cross-validation, rho for AIC. Card: cards/equal-choice.md"""
from lib import *
from equal_vs_free import fit

ROUND = {.4: (1, [.0102, .00522, .882, .171, 1.9]), .55: (1, [.0215, .00862, .622, .131, .195]), .75: (1, [.0194, .00848, .378, .08, .0658]), 1: (.92, [.0665, .0182, .301, .08, .02])}        # u: rho, where the solver starts
SHARP = {.43: [.0045, .0027, .81, .156, 1.8], .55: [.0319, .0102, .848, .183, 1.], .75: [.0244, .00889, .433, .096, .178], 1: [.0516, .0144, .306, .08, .0369], 1.25: [.12, .0245, .6, .25, .1]}
SPIKE = {.45: [.431, .0105], .6: [.396, .0246], .8: [.283, .0498], 1.25: [.0234, .0211], 1.6: [.00257, .00548]}                                                                                # rho
EXP = [.45, .55, .7, .85]


def valley(v): return ['lines', dict(x=[0., PLACE, 1.], left=[2 - v, v, 2 - v])]
def two(sharp):
    "a narrow peak with mass m and half-width h at the bottom of a valley, and a hill beside it"
    def make(m, h, M, H, v):
        if m + M >= 1 or v >= 2: raise ValueError
        peak = ['lines', dict(x=[PLACE - h, PLACE, PLACE + h], left=[0., 1., 0.])] if sharp else ['bump', {}, PLACE, h]
        return Density('I', [m, *peak], [M, 'bump', {}, 1 - PLACE, H], [1 - m - M, *valley(v)])
    return make
def one(m, h): return Density('I', [m, 'bump', {}, PLACE, h], [1 - m, *valley(.03)])
def cusp(e, w=.2, h=.05): return Density('I', [w / 2, 'cusp', dict(e=e), PLACE, h], [w / 2, 'cusp', dict(e=e), PLACE, h, True], [1 - w, *ramp()[1:]])


def rows():
    yield use('ramp-s9.6', 'control', 1.026, 'control')
    for u, (rho, x) in ROUND.items(): yield row(f'round-u{u:g}', 'u, round peak', u, fit(two(False), dict(u=u, rho=rho, F=2, J=6.5), x), 'the steep places are ' + ('low, the hill makes the integral of f^2 large' if u < 1 else 'as high as f is on average'))
    for u, x in SHARP.items(): yield row(f'sharp-u{u:g}', 'u, sharp peak', u, fit(two(True), dict(u=u, rho=1, F=2, J=6.5), x), 'the same with a corner at the peak, which (S) allows')
    for r, x in SPIKE.items(): yield row(f'spike-rho{r:g}', 'rho, peak', r, fit(one, dict(rho=r, F=2), x), 'steep where f is ' + ('high: AIC takes too few bins' if r < 1 else 'low: AIC takes too many bins'))
    for r in EXP: yield row(f'exp-rho{r:g}', 'rho, exponential', r, fit(lambda a: Density('I', [1., 'expcut', dict(r=a)]), dict(rho=r), [2 * r**-3.]), 'a cut exponential: only rho moves, equal bins are nearly the best bins')
    for e in (.55, .75): yield row(f'cusp-S{e:g}', '(S) fails', e, cusp(e), f'a peak with exponent {e:g}: in H^1, and the integral in (S) has order t^{2 * e - 1:.1f}', role='near miss', breaks='(S)')
    yield row('zero-S0.75', '(S) fails', .75, Density('I', [1., 'power', dict(e=.75)]), 'a zero with exponent 0.75. For cross-validation only (S) fails, for AIC also f >= eps', role='near miss', breaks='(S)')
    yield row('triangle', 'f reaches 0', 1, Density('I', [1., 'power', dict(e=1.)]), '2x: (S) holds, but f is 0 at 0 and the integral of f\'^2/f is infinite, so rho is too', role='near miss', breaks='f >= eps')
