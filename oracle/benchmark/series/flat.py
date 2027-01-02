"""flat: what does a stretch without slope cost? Card: cards/flat.md"""
from scipy.optimize import brentq, root
from lib import *

Q = [.05, .25, .5, .75, .9, .97]              # flat mass
SHARES = dict(rise=[PLACE, 1 - PLACE], mesas=[.13, .27, .17, .25, .18])       # of each plateau in the flat width
THETA = dict(rise=.4, mesas=1.)
PIECES = [2, 4, 8, 16, 32]


def numbers(x, y):
    "flat mass, Theta, F and the part of Theta on slopes below half the steepest, for the linear interpolation of y at x. Closed form"
    x, y = np.array(x), np.array(y); h = np.diff(x); y = y / (h * (y[1:] + y[:-1]) / 2).sum(); l, r = y[:-1], y[1:]; b = np.abs(r - l) / h; flat = b == 0; b[flat] = 1.
    th = 1.5 * b**(-1 / 3) * np.abs(r**(2 / 3) - l**(2 / 3)); J = .6 * b**(-1 / 3) * np.abs(r**(5 / 3) - l**(5 / 3))
    return (h * l)[flat].sum(), th.sum(), (b * b * h)[~flat].sum()**(1 / 3) / J.sum(), th[b < b.max() / 2].sum()


def profile(shares, w, a, tilt=0.):
    """between 1-a and 1+a, up and down in turn, on slopes of total width w. The rest of [0,1] is flat.
    With a tilt (for one slope up) the steep slope does only the share 1-tilt of the way, and the two outer parts do the rest"""
    K = len(shares) - 1; s = np.cumsum(np.array(shares) * (1 - w)); x = [0.]; y = [1 - a]
    for i in range(K):
        sg = 1 if i % 2 == 0 else -1; x += [s[i] + i * w / K, s[i] + (i + 1) * w / K]
        y += [1 - sg * a, 1 + sg * a] if not tilt else [1 - a + 2 * a * tilt * shares[0], 1 + a - 2 * a * tilt * shares[1]]
    return [float(v) for v in x + [1.]], [float(v) for v in y + [1 + a if K % 2 else 1 - a]]


def plateaus(shares, q, Theta):
    def width(a): return brentq(lambda w: numbers(*profile(shares, w, a))[0] - q, 1e-6, 1 - 1e-6, xtol=1e-14)
    a = brentq(lambda a: numbers(*profile(shares, width(a), a))[1] - Theta, 1e-3, .97, xtol=1e-13); return profile(shares, width(a), a)


def tilted(shares, F, Theta):
    "no flat piece, but the same F and Theta. Half of the natural lengths lie on the gentle parts"
    w0 = (8 * F**3)**-.5; c = lambda z: 1 / (1 + np.exp(-z)); g = lambda z: numbers(*profile(shares, *c(np.array(z))))
    s = root(lambda z: [g(z)[1] / Theta - 1, g(z)[2] / F - 1, g(z)[3] / Theta - .5], [np.log(w0 / (1 - w0)), -.5, 0.], tol=1e-12); assert s.success; return profile(shares, *c(s.x))


def pieces(k, kind):
    "k pieces with unequal widths, cut beside the multiples of 1/k. Heights up and down, or a staircase from 0.4 to 1.6"
    x = [0.] + [(i + .6 * ((i * 2**.5) % 1 - .5)) / k for i in range(1, k)] + [1.] if k > 2 else [0., PLACE, 1.]
    return Density('I', [1, 'steps', dict(x=x, y=[1.5 if i % 2 else .5 for i in range(k)] if kind == 'blocks' else [.4 + 1.2 * i / (k - 1) for i in range(k)])])


def rows():
    for fam in SHARES:
        for q in Q:
            x, y = plateaus(SHARES[fam], q, THETA[fam])
            yield row(f'flat-{fam}-q{q:g}', fam, q, Density('I', [1, 'lines', dict(x=x, left=y)]), 'one slope between two plateaus' if fam == 'rise' else 'four slopes up and down between five plateaus')
    for q in (.5, .75, .9):
        F = numbers(*plateaus(SHARES['rise'], q, THETA['rise']))[2]; x, y = tilted(SHARES['rise'], F, THETA['rise'])
        yield row(f'flat-tilted-q{q:g}', 'rise', 0, Density('I', [1, 'lines', dict(x=x, left=y)]), f'F and Theta of flat-rise-q{q:g}, but gentle slopes in place of the plateaus', role='control')
    yield use('uniform', 'blocks', 1)
    for kind in ('blocks', 'stairs'):
        for k in PIECES:
            if kind == 'blocks' or k > 2: yield row(f'flat-{kind}-{k}', kind, k, pieces(k, kind), f'{k} flat pieces, {"up and down, so every jump is a turn" if kind == "blocks" else "a staircase of fixed total height"}')
