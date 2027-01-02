"""few-cuts: the best step function with k pieces, when another one is nearly as good. Card: cards/few-cuts.md
python3 series/few_cuts.py [id ...] searches all local minima for k = 2, ..., 5 and prints the tables in the card"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from itertools import combinations
from scipy.optimize import brentq, fsolve
from lib import *

SIGMAS = [.25, .5, 1, 2, 4]          # the gap in loss at n = 10^4, in standard deviations of the noise that decides
K = dict(rises=2, bumps=3)           # the number of pieces
START = dict(rises=([.69], [.316]), bumps=([.665, .752], [.235, .322]))          # near the best and the second best cuts


# ---------------------------------------------------------------- the loss of k pieces with inner cuts t, exact from the distribution function
def heights(m, t): e = np.r_[0., t, 1.]; h = np.diff(e); return h, np.diff(m.cdf(e)) / h
def gain(m, t): h, a = heights(m, t); return float(a * a @ h)                     # the loss is int f^2 minus this
def slope(m, t): _, a = heights(m, t); return (a[1:] - a[:-1]) * (2 * m.pdf(t) - a[:-1] - a[1:])         # first derivative of the loss
def second(m, t):
    "second derivative of the loss"
    h, a = heights(m, t); f, g = m.at(t, 0.); H = np.diag(2 * g * (a[1:] - a[:-1]) - 2 * (f - a[:-1])**2 / h[:-1] - 2 * (f - a[1:])**2 / h[1:])
    for j in range(len(t) - 1): H[j, j + 1] = H[j + 1, j] = 2 * (f[j] - a[j + 1]) * (f[j + 1] - a[j + 1]) / h[j + 1]
    return H
def descend(m, t, it=60):
    "Newton steps that go down, from t to a stationary point"
    t = np.array(t, float)
    for _ in range(it):
        w, U = np.linalg.eigh(second(m, t)); d = -U @ (U.T @ slope(m, t) / np.maximum(np.abs(w), 1e-9)); big = np.abs(d).max()
        if big < 1e-11: break
        s = min(1., .3 * np.diff(np.r_[0., t, 1.]).min() / big)
        while s > 1e-6 and gain(m, t + s * d) < gain(m, t) - 1e-15: s /= 2
        t = t + s * d
    return t
def minima(m, k):
    "all local minima that a start on a grid finds, best first: (loss, cuts, least eigenvalue of the second derivative)"
    N = {2: 200, 3: 24, 4: 13, 5: 10}[k]; T = Table(m); f2 = T.I(T.f**2); out = []
    for c in combinations(np.arange(1, N) / N, k - 1):
        t = descend(m, c)
        if np.diff(np.r_[0., t, 1.]).min() < 1e-4 or np.abs(slope(m, t)).max() > 1e-8 or any(np.abs(t - o[1]).max() < 1e-4 for o in out): continue
        e = np.linalg.eigvalsh(second(m, t)).min()
        if e > -1e-6: out.append((f2 - gain(m, t), t, float(e)))
    return sorted(out, key=lambda o: o[0])
def sigmas(m, s, t, n=1e4):
    "the loss at t minus the loss at s, over the standard deviation of the difference of their training scores for n observations"
    e = np.unique(np.r_[0., s, t, 1.]); p = np.diff(m.cdf(e)); mid = (e[1:] + e[:-1]) / 2; h = [heights(m, c)[1][np.searchsorted(c, mid)] for c in (s, t)]; d = 2 * (h[0] - h[1])
    return float((gain(m, s) - gain(m, t)) * np.sqrt(n) / np.sqrt(p @ d**2 - (p @ d)**2))


# ---------------------------------------------------------------- the densities
def rises(w, a=.3, b=PLACE, s=.015): return Density('I', [.5, 'uniform', {}], [.5 * w, 'rise', dict(c=a, s=s)], [.5 * (1 - w), 'rise', dict(c=b, s=s)])
def bumps(w): return Density('I', [.8, 'uniform', {}], [.2 * w, 'bump', {}, .28, .08], [.2 * (1 - w), 'bump', {}, PLACE, .08])


def with_gap(make, start, z):
    f = lambda w: (lambda m: sigmas(m, *(descend(m, t) for t in start)) - z)(make(w)); return make(brentq(f, .42 if make is bumps else .6, .71, xtol=1e-15))


def level():
    "two rises so close that they just act as one: the first three derivatives of the loss vanish at the best cut"
    def eq(v):
        m = rises(v[1], v[2], .78); t = lambda d: np.array([v[0] + d]); return slope(m, t(0))[0], second(m, t(0))[0, 0], (second(m, t(1e-4)) - second(m, t(-1e-4)))[0, 0] / 2e-4
    v, _, ok, msg = fsolve(eq, [.7, .5, .62], full_output=True, xtol=1e-13); assert ok == 1, msg; return rises(float(v[1]), float(v[2]), .78)


def rows():
    for fam, make, what in (('rises', rises, 'two steep rises, one cut: at which of them?'), ('bumps', bumps, 'two bumps, two cuts: around which of them?')):
        for z in SIGMAS: yield row(f'few-cuts-{fam}-{z:g}', fam, z, with_gap(make, START[fam], z), what)
        yield row(f'few-cuts-{fam}-tie', fam, 0, with_gap(make, START[fam], 0), what + ' Both are equally good', role='near miss', breaks='the best step function is unique')
    yield row('few-cuts-level', 'rises', 'no second minimum', level(), 'two rises at the distance where one best cut is about to become two', role='near miss', breaks='the second derivative is positive definite')
    yield row('few-cuts-corner', 'rises', 'no second minimum', Density('I', [1, 'lines', dict(x=[0., PLACE, 1.], left=[.5, 1., 1.5])]), 'a corner exactly at the best cut, so the loss has two second derivatives there', role='near miss', breaks='f is C^1')
    yield use('square', 'rises', 'no second minimum', role='near miss', breaks='f > 0')
    yield use('ramp-s9.6', 'rises', 'no second minimum', role='control')


if __name__ == '__main__':
    every = dict((r['id'], r['density']) for r in rows() if r['density'] is not None); every['ramp'] = Density('I', ramp(.94)); every['square'] = Density('I', [1, 'beta', dict(a=3., b=1.)])
    for i in sys.argv[1:] or every:
        for k in (2, 3, 4, 5):
            M = minima(every[i], k); z = f'{sigmas(every[i], M[0][1], M[1][1]):.3g}' if len(M) > 1 else '-'
            print(i, f'k={k} local minima: {len(M)}, gap in sd at n=10^4: {z} |', *(f'{L:.6g} at {np.round(t, 4).tolist()} (eig {e:.3g})' for L, t, e in M[:3]), flush=True)
