"""hidden: a local ripple on a line. Its width moves, its size in L^2 does not. Card: cards/hidden.md"""
from lib import *
from onset import slope

N0 = 1e5
PAIR = [1, 1.8, 3.2, 5.6, 10]                 # width of a bend, in natural lengths of the line at n = N0
TRAIN = [1, 1.4, 2, 2.8, 4]
LINE = solve(slope, 'Theta', .96, 1e-4, 2.)   # this is ramp-s9.6
SIZE = 2 * LIMIT * tags(LINE)['J'] * N0**(-2 / 3)


def ripple(k, w):
    "2k bends of width w around PLACE with integrated square SIZE"
    l, r = LINE.spec[0][2]['left']; f = l + (r - l) * PLACE; wide = w * (f / (N0 * (r - l)**2))**(1 / 3) * k
    return Density('I', [1., 'ripple', dict(b=r - l, a=(SIZE / (wide * (5 / 16 if k == 1 else 3 / 8)))**.5, c=PLACE, r=wide, k=k)])


def rows():
    yield use('ramp-s9.6', 'control', 'none', 'control')
    for w in PAIR: yield row(f'ripple-w{w:g}', 'pair', w, ripple(1, w), 'one bend up and one down' + (', wide enough to be seen by every pilot' if w == 10 else ''))
    for w in TRAIN: yield row(f'train-w{w:g}', 'train', w, ripple(3, w), 'six bends with the same total size, so each of them is fainter')
