"""onset: how many natural lengths does a monotone piece need before the limit holds? Card: cards/onset.md"""
from lib import *

S = [.3, .6, 1.2, 2.4, 4.8, 9.6, 18.]         # s_n at n = 1000, which is 10 Theta for one piece


def slope(b): return Density('I', ramp(b))
def curved(w): return Density('I', [1 - w, 'uniform', {}], [.4 * w, 'beta', dict(a=2., b=1.)], [.6 * w, 'beta', dict(a=3., b=1.)])          # the slope is w (0.8 + 3.6 x)


def rows():
    for s in S:
        yield row(f'ramp-s{s:g}', 'ramp', s, solve(slope, 'Theta', s / 10, 1e-4, 2.), 'a straight line of a given slope')
        yield row(f'curved-s{s:g}', 'curved', s, solve(curved, 'Theta', s / 10, 1e-4, 1.), 'a parabola whose slope grows by a factor 5.5, so the natural length varies')
    yield row('square', 'square', 22.9, Density('I', [1, 'beta', dict(a=3., b=1.)]), '3x^2: the steepest monotone density with constant natural length, F = 1')
    yield row('uniform', 'control', 0, Density('I', [1, 'uniform', {}]), 'no slope at all: one bin has loss zero', role='control')
