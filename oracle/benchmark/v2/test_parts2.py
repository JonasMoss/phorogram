"""python3 test_parts2.py: checks parts2.py against mpmath with 90 digits, prints the largest relative errors, and compares the tags of version 1 with the truth.
Takes under a minute. By an AI agent. No human has read this."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import parts2 as P
from parts2 import Density as D, KINDS
from tags import Table, tags, rough
import classes
import mpmath as mp
mp.mp.dps = 90; M = mp.mpf

# each kind by its definition: the density without its constant, the integral of it from 0 to t, and the integral of its square
def log_int(g, k, t): L = 1 - mp.log(t); return sum((-1)**j * mp.binomial(k, j) * mp.exp(j + 1) * M(j + 1)**(-g - 1) * mp.gammainc(g + 1, (j + 1) * L) for j in range(k + 1))
def shift_int(b, d, t): return ((t + d)**(1 - b) - d**(1 - b)) / (1 - b)
def powers(L, t): return sum(c * t**(p + 1) / (p + 1) for c, p in L)
def logpole(g, k=0): g = M(g); return lambda t: (1 - t)**k * (1 - mp.log(t))**g, lambda t: log_int(g, k, t), log_int(2 * g, 2 * k, M(1))
def pureshift(b, d): b, d = M(b), M(d); return lambda t: (t + d)**-b, lambda t: shift_int(b, d, t), shift_int(2 * b, d, M(1))
def shift(b, d): b, d = M(b), M(d); A = (1 + d)**-b; return lambda t: (t + d)**-b - A, lambda t: shift_int(b, d, t) - A * t, shift_int(2 * b, d, M(1)) - 2 * A * shift_int(b, d, M(1)) + A * A
def twoterm(b, c, k): b, c, k = M(b), M(c), M(k); return lambda t: t**-b * (1 + c * t**k), lambda t: powers([(1, -b), (c, k - b)], t), powers([(1, -2 * b), (2 * c, k - 2 * b), (c * c, 2 * k - 2 * b)], M(1))
def beta(a, b): a, b = M(a), int(b); L = lambda p, m: [((-1)**j * mp.binomial(m, j), p + j) for j in range(m + 1)]; return lambda t: t**(a - 1) * (1 - t)**(b - 1), lambda t: powers(L(a - 1, b - 1), t), powers(L(2 * a - 2, 2 * b - 2), M(1))
def power(e): e = M(e); return lambda t: t**e, lambda t: t**(e + 1) / (e + 1), 1 / (2 * e + 1)

CASES = dict(logpole=[dict(g=g, k=k) for g in (.05, .5, 1., 2., 4.) for k in (0, 1, 2, 5)], pureshift=[dict(b=b, d=d) for b in (.01, .1, .25, .4, .49) for d in (1e-14, 1e-12, 1e-6, 1e-3, .1, 1.)],
             twoterm=[dict(b=b, c=c, k=k) for b in (.05, .25, .4, .49) for c in (-.1, -.5, -.99, -1.) for k in (.1, .5, 2.)], beta=[dict(a=1 - b, b=6.) for b in (.05, .25, .4, .49)], power=[dict(e=e) for e in (1., 1.5, 2., 2.5, 3., 3.5)])
CASES['shift'] = CASES['pureshift']
T = np.r_[10.**np.arange(-30, 0), 3e-13, 3e-5, .02, .3, .499, .5, .501, .7, .9, .99, .999, 1 - 1e-6]
rel = lambda a, b: float(abs((M(float(a)) - b) / b)) if b else float(abs(M(float(a))))


def against_mpmath():
    print('largest relative errors, t from 1e-30 to 1 - 1e-6. Quantiles: in t for u <= 0.99, and in u for all u up to 1 - 1e-12')
    for k, cases in CASES.items():
        E = {}; add = lambda name, e, a: E.__setitem__(name, max(E.get(name, (-1., None)), (e, str(a)), key=lambda z: z[0]))
        for a in cases:
            f, F, S = globals()[k](**a); Z = F(M(1)); b = KINDS[k](**a); y, h = b.fd(T); c = b.cdf(T); assert (b.cdf([0., 1.]) == [0, 1]).all() and b.ppf(0.) == 0 and abs(b.cdf(b.ppf(1.)) - 1) < 1e-14, (k, a)
            for i, x in enumerate(map(M, map(float, T))):
                e = x * M(10)**-30; add('pdf', rel(y[i], f(x) / Z), (a, T[i])); add('derivative', rel(h[i], (f(x + e) - f(x - e)) / (2 * e) / Z), (a, T[i])); add('cdf', rel(c[i], F(x) / Z), (a, T[i]))
            u = np.r_[c[c <= .99], .01, .5, .9, .99, 1 - 1e-6, 1 - 1e-12]; x = b.ppf(u)
            for v, q in zip(u, map(M, map(float, x))):
                r = F(q) / Z - M(float(v)); add('cdf of quantile', float(abs(r / M(float(v)))), (a, v))
                if v <= .99: add('quantile', float(abs(r * Z / (q * f(q)))), (a, v))          # one Newton step: the error of t
            t = Table(D('I', [1, k, a])); steep = k == 'twoterm' and a['b'] > .48 or k == 'beta' and a['a'] < .52; add('int f^2 at order 0.49' if steep else 'int f^2', rel(t.I(t.f**2), S / Z**2), a)     # Table drops t < 1e-206, where f' overflows
            if a == cases[1]: assert abs(mp.quad(f, [0, M(10)**-20, M(10)**-10, M(10)**-3, M(1) / 10, 1]) / Z - 1) < 1e-8, (k, 'the formula itself')
        print(f'  {k:10s}', *(f'{n} {e:.1e}' for n, (e, _) in E.items())); print('             worst at', '; '.join(f'{n} {w}' for n, (e, w) in E.items() if e > 2e-14) or '-')
        assert all(e < (2e-4 if '0.49' in n else 1e-12) for n, (e, _) in E.items()), (k, E)


def two_samples():
    "the Hellinger distance against a hypergeometric function and mpmath's quadrature, and the solver for d"
    worst = 0.
    for b in (.1, .25, .4, .45, .49):
        f = D('I', [1, 'purepole', dict(b=b)]); B = M(b)
        for d in (1e-12, 1e-9, 1e-6, 1e-3, .1):
            h = P.hellinger(f, D('I', [1, 'pureshift', dict(b=b, d=d)])); d = M(d); a = d**(-B / 2) / (1 - B / 2) * mp.hyp2f1(B / 2, 1 - B / 2, 2 - B / 2, -1 / d)
            if h > 9e-8: worst = max(worst, rel(h, 2 - 2 * a * mp.sqrt((1 - B) / shift_int(B, d, M(1)))))
    print(f'  H^2 for purepole and pureshift, where it is above 1e-7: {worst:.1e}'); assert worst < 1e-9
    line, c = ['lines', dict(x=[0., 1.], left=[.5, 1.5])], 2**-.5; make = lambda k, a: D('I', [.9, *line], *[[.05, k, a, c, .25, q] for q in (False, True)]); f = make('pole', dict(b=.4)); near = lambda d: make('shift', dict(b=.4, d=d))
    d = P.partner(1e7, f, near); p, _, _ = shift(.4, 0); q, _, _ = shift(.4, d); Zp, Zq = shift_int(M(.4), M(0), M(1)) - 1, shift(.4, d)[1](M(1)); mp.mp.dps = 25
    y = lambda t, s: (lambda g: (mp.sqrt(g + M(.2) * p(t) / Zp) - mp.sqrt(g + M(.2) * q(t) / Zq))**2)(M(.9) * (M(.5) + M(c) + s * t / 4)); cut = [0] + [M(10)**-i for i in range(24, 0, -1)] + [1]
    e = rel(P.hellinger(f, near(d)), sum(mp.quad(lambda t: y(t, s), cut) for s in (1, -1)) / 4); mp.mp.dps = 90; print(f'  H^2 = 1e-7 for a pole inside, d = {d:.3g}: {e:.1e}'); assert e < 1e-9
    for n in (1e3, 1e5, 1e7): assert abs(P.apart(f, near(P.partner(n, f, near))) / n - 1) < 1e-9
    try: P.partner(1e2, f, near); assert False
    except ValueError: pass


def old_kinds():
    "what the old kinds cover, and the old kinds as limits of the new ones"
    x = np.r_[1e-20, 1e-9, .01, .2, .7, .99]; same = lambda a, b, tol: np.testing.assert_allclose(a, b, rtol=tol)
    same(KINDS['twoterm'](.3, -1., .3).pdf(x), KINDS['pole'](.3).pdf(x), 1e-13); same(KINDS['shift'](.3, 1e-40).pdf(x), KINDS['pole'](.3).pdf(x), 1e-13); same(KINDS['pureshift'](.3, 1e-40).pdf(x), KINDS['purepole'](.3).pdf(x), 1e-13)
    for k, old in ((.1, ('purepole', dict(b=.3 - .1))), (.3, ('uniform', {})), (1., ('power', dict(e=1 - .3)))):          # t^-.3 (1 + 2 t^k) as a mixture
        m = D('I', [1 / .7, 'purepole', dict(b=.3)], [2 / (.7 + k), *old]); same(m.pdf(x), x**-.3 * (1 + 2 * x**k) / (1 / .7 + 2 / (.7 + k)), 1e-13)
    for e in np.arange(1, 4, .5):
        for x0 in np.random.default_rng(0).uniform(0, 1, 50): m = D('I', [.5, 'uniform', {}], [.5, 'power', dict(e=e), x0, 1 - x0]); assert not rough(m)[0] and {(q[0], q[2]) for q in rough(m)[1]} == {(x0, e)} and classes.order(m) == e + .5, (e, x0)
    for m, want in ((5.5, 5.), (6., 5.5)): assert classes.order(D('I', [.9, 'uniform', {}], [.1, 'beta', dict(a=12., b=m), .1, .5])) == want      # the end at .6 of a beta density


def old_tags():
    "what the tags of version 1 say. A logarithmic pole: in L^2, p* = 1 and not attained, no bounded variation, s* = 1/2, J finite"
    for g, k, two in ((.5, 0, 0), (1., 0, 0), (2., 0, 0), (1., 2, 1), (.5, 5, 1)):
        m = D('I', [1, 'logpole', dict(g=g)]) if not two else D('I', [.9, 'uniform', {}], *[[.05, 'logpole', dict(g=g, k=k), .6, .25, q] for q in (False, True)]); t = tags(m)
        assert (t['L2'], t['BV'], t['H1'], t['S'], t['pstar'], t['pstar_attained'], t['jumps'], min(q[2:] for q in t['rough'])[1]) == (True, False, False, False, 1., False, 0, 'pole') and classes.order(m) == classes.order(m, True) == .5
        if not two: a = (4 * M(g) - 2) / 3; J = (M(g)**2 * mp.e)**(M(1) / 3) * M(3)**(a + 1) * mp.gammainc(a + 1, M(1) / 3) / log_int(g, 0, M(1))**(M(4) / 3); assert rel(t['J'], J) < 1e-10, (g, t['J'], J)
        y = [classes.modulus(m, 2.**-j) for j in (12, 13)]; print(f'  logpole({g:g}, {k}), {1 + two} sides: order of the L2 modulus between h = 2^-12 and 2^-13: {np.log2(y[0] / y[1]):.3f}. The limit is 1/2, up to logarithms')
    for b in (.1, .4): t = tags(D('I', [1, 'pureshift', dict(b=b, d=1e-9)])); assert t['H1'] and t['S'] and t['BV'] and t['rough'] == [] and t['beta'] == 0; print(f"  pureshift({b}, 1e-9) counts as regular, with J = {t['J']:.3g} and F = {t['F']:.3g}")


if __name__ == '__main__':
    for f in (against_mpmath, two_samples, old_kinds, old_tags): f(); print('ok', f.__name__, flush=True)
