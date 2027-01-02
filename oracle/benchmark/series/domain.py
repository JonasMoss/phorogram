"""domain: what does it cost not to know where the density ends? Card: cards/domain.md"""
from lib import *

R = [.125, .25, .5, 1., 1.3]                 # f at the end of its interval, divided by the integral of f^2


def wave(d, r): return Density(d, [1, 'wave', dict(k=1, a=1., phase=float(np.arccos(1 - 1.5 * r)) / (2 * np.pi))])       # the integral of f^2 is 3/2
def end(m): t = tags(m); return t['ends'][0] / t['f2']
def fold(d, r): return Density(d, *solve(lambda c: Density('H', [1, 'folded', dict(c=c)]), end, r, 1e-2, 5.).spec)


def rows():
    for d, known in (('I', 'known'), ('R', 'unknown')):
        where = 'on its interval' if d == 'I' else 'told that the domain is the line'
        yield row(f'domain-wave-r0-{d}', f'wave, {known}', 0., wave(d, 0.), f'the wave vanishes at both ends, so the domain should not matter, {where}', role='control')
        for r in R: yield row(f'domain-wave-r{r:g}-{d}', f'wave, {known}', r, wave(d, r), f'one period of a wave, moved around the circle until its two ends have a given height, {where}')
    for d, known in (('H', 'known'), ('R', 'unknown')):
        where = 'on the half-line' if d == 'H' else 'told that the domain is the line'
        yield row(f'domain-fold-r0.001-{d}', f'fold, {known}', .001, fold(d, .001), f'a normal density that ends far from 0, {where}', role='control')
        for r in R: yield row(f'domain-fold-r{r:g}-{d}', f'fold, {known}', r, fold(d, r), f'a normal density folded at 0, so that it starts with a given height, {where}')
