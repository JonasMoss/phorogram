"""equal-vs-free: the limiting price F of equal bins moves, J does not. Card: cards/equal-vs-free.md"""
from lib import *

BUMPS = [1.5, 2.5, 5, 10, 20, 30]             # F
STEPS = [1.5, 2.5, 5, 10, 20]


def fit(make, targets, start, tol=1e-7):
    """the density make(a, b, ...) with tags(...) = targets. Newton's method for the logarithms of the (positive) parameters, from
    `start`. If there are more parameters than targets, each step is as short as possible"""
    y, T = np.log(start), np.log(list(targets.values()))
    def off(y): g = tags(make(*map(float, np.exp(y)))); return np.log([g[k] for k in targets]) - T
    v = off(y)
    for _ in range(40):
        if np.abs(v).max() < tol: return make(*map(float, np.exp(y)))
        d = np.linalg.lstsq(np.array([(off(y + 1e-5 * e) - v) / 1e-5 for e in np.eye(len(y))]).T, -v, rcond=None)[0]; a = min(1, .5 / np.abs(d).max())
        while a > 1e-4:
            try: w = off(y + a * d)
            except (ValueError, TypeError): w = v         # outside the family
            if np.abs(w).max() < np.abs(v).max(): break
            a /= 2
        else: break
        y, v = y + a * d, w
    raise ValueError(f'fit: {targets} not reached, parameters {np.exp(y)}, off by {v}')


def bump(m, h): return Density('I', [m, 'bump', {}, PLACE, h], [1 - m, *ramp()[1:]])
def step(s, b): return Density('I', [.3, 'rise', dict(c=PLACE, s=s)], [.7, *ramp(b)[1:]])


def rows():
    yield use('ramp-s9.6', 'control', 1.008, 'control')
    yield use('square', 'control', 1, 'control')
    for F in BUMPS:
        m = .75 * F**-1.5; d = fit(bump, dict(F=F, J=3.), [m, m**(4 / 3) / 1.2])
        yield row(f'bump-F{F:g}', 'bump', F, d, f'a bump of mass {d.spec[0][0]:.2g} on a line. About two thirds of J belong to the bump, and F is about half of the most that a bump of this mass allows')
    for F in STEPS:
        yield row(f'step-F{F:g}', 'step', F, fit(step, dict(F=F, J=1.), [.1 * F**-2.3, .2 * F**.7]), 'a smooth step on a line, monotone. The steeper the step, the more it is like a jump' + ('. Still like a jump at n = 10^6' if F == 20 else ''))
