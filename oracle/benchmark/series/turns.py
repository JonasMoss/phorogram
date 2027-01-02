"""turns: the number of turns moves, J, Theta and F do not. Card: cards/turns.md"""
from lib import *
from equal_vs_free import fit

ZIGZAG = [1, 2, 4, 8, 16, 32]
WAVE = [2, 4, 8, 16, 32, 64]


def zigzag(t, s):
    "slopes s and -s in turn, with t corners at distance 1/t. The first is at PLACE/t"
    x = np.r_[0., (np.arange(t) + PLACE) / t, 1.]; y = np.r_[0., np.cumsum(s * np.diff(x) * (-1.)**np.arange(t + 1))]; y += 1 - np.diff(x) @ (y[1:] + y[:-1]) / 2
    return Density('I', [1., 'lines', dict(x=x.tolist(), left=y.tolist())])
def wave(t, a): return Density('I', [1., 'wave', dict(k=t // 2, a=a, phase=1 - PLACE)])


def rows():
    T = dict(Theta=1.5)
    yield row('updown-t0', 'control', 0, fit(lambda b: Density('I', ramp(b)), T, [1.6]), 'the straight line with the same number of natural lengths: no turn', role='control')
    for t in ZIGZAG: yield row(f'updown-t{t}', 'zigzag', t, fit(lambda s: zigzag(t, s), T, [1.8]), 'up and down with one slope and sharp corners: F is near 1, since the natural length hardly varies')
    for t in WAVE: yield row(f'wave-t{t}', 'wave', t, fit(lambda a: wave(t, a), T, [1. / t]), 'a cosine wave: round turns, where the natural length is long')
    for r in (2., 3.): yield row(f'endless-{r:g}', 'endless', r, Density('I', [1., 'zigzag', dict(q=1., r=r, amp=1.)]), 'in H^1, with infinitely many turns: corners at 1/k, and swings of order k^-r', role='near miss', breaks='finitely many turns')
