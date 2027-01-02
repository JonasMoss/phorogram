"""stationary: does one point with f' = 0 matter, if f is not flat around it? Card: cards/stationary.md"""
from lib import *

ORDERS = [2, 4, 8]          # of f - f(x0) at the point x0 = PLACE
REACH = .25                 # the slope is smaller than elsewhere within this distance


def rows():
    for shape in ('inflection', 'peak'):
        for m in ORDERS:
            d = solve(lambda s: Density('I', [1, 'bend', dict(c=PLACE, d=REACH, m=m, slope=s, shape=shape)]), 'Theta', .96, .1, 2.)
            yield row(f'stationary-{shape}-{m}', shape, m, d, f"a zero of f' with |f - f(x0)| like d^{m}, {'between two rising slopes' if shape == 'inflection' else 'at the top of a peak'}")
    yield use('ramp-s9.6', 'inflection', 1, role='control')        # the same Theta on a straight line, with no stationary point
    tent = lambda a: Density('I', [1, 'lines', dict(x=[0., PLACE, 1.], left=[1 - a * PLACE, 1., 1 - a * (1 - PLACE)])])
    yield row('stationary-tent', 'peak', 1, solve(tent, 'Theta', .96, .1, 1.41), 'the same Theta and a turn at the same place, but with a corner in place of the stationary point', role='control')
