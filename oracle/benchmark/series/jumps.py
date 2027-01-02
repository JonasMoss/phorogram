"""jumps: their number and their size. Card: cards/jumps.md"""
from lib import *

N = [1, 2, 4, 8, 16]
SUM = .8                  # the root of the sum of the squared heights, the same for every number
Z = [2, 3.5, 6, 10.5]      # height in units of the noise over one natural length at n = 10^4


def places(k):
    "k places in general position, in k equal cells: the fractional parts of roots of primes move them by up to 0.3 cells"
    P = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53][:k]
    return [PLACE] if k == 1 else [(i + .2 + .6 * (p**.5 % 1)) / k for i, p in enumerate(P)]
def battlement(P, height, b):
    "down and up by `height` at the places P, around the line from 1 - b/2 to 1 + b/2"
    k = len(P); x = np.r_[0., P, 1.]; s = height / 2 * (-1)**np.arange(1, k + 2); y = 1 - b / 2 + b * x
    return Density('I', [1, 'lines', dict(x=x.tolist(), left=(y[:-1] - s).tolist(), right=(y[1:] - s).tolist())])
def noise(height): "height over sqrt(f/(n l)) with n = 10^4, f = 1 and the natural length l = n^(-1/3)"; return height * 1e4**(1 / 3)


def rows():
    for k in N:
        h = SUM / k**.5
        yield row(f'jumps-line-{k}', 'on a line', k, battlement(places(k), h, 1.), f'{k} jumps of height {h:.2g} on a line, so J > 0')
        yield row(f'jumps-flat-{k}', 'piecewise constant', k, battlement(places(k), h, 0.), f'{k} jumps of height {h:.2g} and nothing else, so J = 0 and {k + 1} bins are enough')
    for z in Z: yield row(f'jump-size-{z}', 'size', z, battlement([PLACE], z / noise(1), 1.), f'one jump of {z} noise units: where do free bins begin to see it?')
    yield use('jumps-line-1', 'size', round(noise(SUM), 1))
    yield row('jumps-none', 'control', 0, battlement([PLACE], 0., 1.), 'the line without a jump', role='control')
    yield row('jump-and-cusp', 'on a line', 1, Density('I', [.8, *ramp(1.)[1:]], [.1, 'cusp', dict(e=1.), PLACE, .25], [.05, 'cusp', dict(e=.35), 7**-.5, .2], [.05, 'cusp', dict(e=.35), 7**-.5, .2, True]),
              'one jump, and a cusp beside it', role='near miss', breaks='no cusp')
