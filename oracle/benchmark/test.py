"""python3 test.py: checks of the parts, the tags and the curves. Takes under a minute."""
import os, sys
import numpy as np
from scipy.special import gammaln
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from parts import Density as D, KINDS, INF
from tags import Table, tags
import curves as C

PARAMS = dict(lines=dict(x=[0, .3, 1], left=[1, 2, .5]), uniform={}, steps=dict(x=[0, .2, 1], y=[1, 3]), zigzag=dict(q=1, r=.6), power=dict(e=.3), purepole=dict(b=.4), pole=dict(b=.45), cusp=dict(e=.3), bump={},
              wave=dict(k=3, a=.9), expcut=dict(r=5), normcut=dict(m=.3, s=.2), rise=dict(c=.5, s=.01), bend=dict(c=.5, d=.1, m=4, slope=1, shape='inflection'), beta=dict(a=2, b=3), ripple=dict(b=1, a=.3, c=.6, r=.2, k=3),gamma=dict(a=.7), weibull=dict(k=2), halfnormal={},
              lognormal=dict(s=1.5), lomax=dict(a=.5), loglogistic=dict(c=2), logtail=dict(p=4), folded=dict(c=1.2), normal={}, student=dict(v=2), logistic={}, subbotin=dict(a=.7))


def close(a, b, tol, what): assert abs(a - b) <= tol * max(abs(b), 1e-300), (what, a, b)


def parts():
    "distribution function against quantiles and against the density, derivative against differences, exponents against f' very near the point, a sample"
    assert set(PARAMS) == set(KINDS); u = np.linspace(.001, .999, 400)
    for k, a in PARAMS.items():
        b = KINDS[k](**a); x = b.ppf(u); assert np.abs(b.cdf(x) - u).max() < 1e-13, k; h = 1e-6 * np.abs(x) + 1e-12
        x = x[[i for i in range(len(x)) if all(abs(x[i] - q) > 2e-3 for q in list(b.mesh)[:50] + [p[0] for p in b.pts])]] if k in ('lines', 'steps', 'zigzag', 'bend') else x; h = 1e-5 * (np.abs(x) + .01 * (b.cdf(1) > .5))
        f, g = b.fd(x); e = np.abs((b.cdf(x + h) - b.cdf(x - h)) / (2 * h) / f - 1); assert np.median(e) < 1e-6, (k, np.median(e))
        df = (b.pdf(x + h) - b.pdf(x - h)) / (2 * h); assert np.median(np.abs(df - g)) <= 1e-5 * np.abs(g).max() + 1e-9, k
        for t0, sd, e in b.pts:
            if t0 == 0 and e < 1:
                d = np.array([1e-60, 1e-50]) * sd; g = np.abs(b.fd(d)[1]); close(np.log(g[1] / g[0]) / np.log(1e10), e - 1, 1e-9, (k, 'exponent'))
        m = D('R', [1, k, a, 3., 2., True]); s = m.sample(20000, [1, 2]); close(np.mean(m.cdf(s)), .5, .02, k); assert np.abs(np.sort(m.cdf(s)) - np.arange(20000) / 20000).max() < .015, k


def known():
    "integrals against closed forms"
    r = .5**.5; t = tags(D('I', [1, 'lines', dict(x=[0, 1], left=[.5, 1.5])])); close(t['rho']**3, np.log(3), 1e-9, 'rho'); close(t['u'], 12 / 13, 1e-9, 'u'); close(t['J'], .6 * (1.5**(5 / 3) - .5**(5 / 3)), 1e-9, 'J')
    t = tags(D('I', [1, 'beta', dict(a=3, b=1)])); close(t['F'], 1, 1e-9, 'F'); close(t['Theta'], 12**(1 / 3), 1e-9, 'Theta')
    t = tags(D('H', [1, 'gamma', dict(a=1)])); close(t['J'], .75, 1e-9, 'J exp'); close(t['Theta'], 3, 1e-9, 'Theta exp'); close(t['F'], .5**(1 / 3) / .75, 1e-9, 'F exp')
    for b in (.1, .2, .24): t = tags(D('I', [1, 'purepole', dict(b=b)])); close(t['J'], (1 - b)**(4 / 3) * b**(2 / 3) / (1 / 3 - 4 * b / 3), 2e-3 if b > .23 else 1e-6, 'J pole'); close(t['pstar'], 1 / (1 + 2 * b), 1e-12, 'p*')
    for a in (.5, 1, 3): t = tags(D('H', [1, 'lomax', dict(a=a)], )); close(t['Theta'], 3 * (a + 1)**(2 / 3) * a**(1 / 3) / a, 1e-5, 'Theta lomax')
    a, b = (tags(D('I', [1, 'zigzag', dict(q=1, r=.6, K=K)])) for K in (1000, 4000)); close(a['J'], b['J'], 1e-3, 'J zigzag'); close(a['Theta'], b['Theta'], 1e-3, 'Theta zigzag')
    t = tags(D('H', [1, 'logtail', dict(p=2)])); y = np.linspace(0, 1, 2000001)[1:]; L = y**-6.; close(t['B'], np.trapezoid(L**(-4 / 3) * (1 + 2 / L)**(1 / 3) * 6 * y**-7., y), 1e-4, 'B logtail')


def classes():
    "class tags that are known"
    r = .5**.5; L = [.5, 'lines', dict(x=[0, 1], left=[.5, 1.5])]
    for m, want in ((D('H', [1, 'gamma', dict(a=1)]), dict(H1=True, S=True, jumps=0, turns=0)), (D('R', [1, 'gamma', dict(a=1)]), dict(H1=False, jumps=1, pstar=1, F=INF, pstar_attained=True)),
                    (D('I', [1, 'power', dict(e=.4)]), dict(H1=False, pstar=5., BV=True, minf=0.)), (D('I', [1, 'power', dict(e=.7)]), dict(H1=True, S=False, pstar=INF)), (D('I', [1, 'uniform', {}]), dict(J=0., F=None, flat=1., H1=True)),
                    (D('I', [.1, 'pole', dict(b=.3), r, .1], L), dict(J=INF, pstar='none', L2=True, BV=False, jumps=0, beta=.3)), (D('I', [.1, 'bump', {}, r, .01], L), dict(H1=True, S=True, jumps=0, turns=2, flat=0.)),
                    (D('I', [.3, 'uniform', {}, r, 1 - r], L), dict(jumps=1, H1=False, pstar=1, places=['other'])), (D('R', [1, 'subbotin', dict(a=1)]), dict(H1=True, S=True, turns=1)), (D('I', [1, 'zigzag', dict(q=1, r=.6)]), dict(BV=False, H1=False, pstar=1 / 1.4)),
                    (D('I', [.1, 'cusp', dict(e=.3), r, .1], [.1, 'cusp', dict(e=.3), r, .1, True], L), dict(jumps=0, H1=False, pstar=1 / .7, BV=True))):
        t = tags(m); [close(t[k], v, 1e-9, (m.spec, k)) if isinstance(v, float) and v < INF and v else None for k, v in want.items()]; assert all(t[k] == v or isinstance(v, float) and v < INF for k, v in want.items()), (m.spec, {k: t[k] for k in want})
        q = Table(m); close(q.I(q.f), 1, 1e-10, 'mass')


def regressions():
    "bugs that were found while the series were made"
    N = lambda c: [1, 'normal', {}, c, 1.]
    close(tags(D('H', [1, 'logtail', dict(p=1.5)]))['f2'], .0274230, 1e-5, 'integral over huge gaps'); assert tags(D('R', N(0.), N(3.)))['flat'] == 0
    assert tags(D('H', [.5, 'uniform', {}], [.5, 'gamma', dict(a=1.), 1., 1.]))['turns'] == 0; o = C.study(D('R', [1, 'uniform', {}])); assert (o['V'] == 0).all() and (o['E'] > 0).all()
    c = .5**.5; t = tags(D('I', [.5, 'power', dict(e=.04), c, 1 - c], [.5, 'power', dict(e=.04), c, c, True])); assert t['jumps'] == 0; close(t['pstar'], 1 / .92, 1e-9, 'small exponent')
    a, b = (tags(D(d, [1, 'logtail', dict(p=4), *r])) for d, r in (('H', []), ('R', [0., 1., True]))); close(a['B'], b['B'], 1e-9, 'log tail to the left')
    t = tags(D('H', [1, 'gamma', dict(a=178.), 0., .45])); close(t['f2'] * .45, np.exp(gammaln(355) - 2 * gammaln(178) - 355 * np.log(2)), 1e-9, 'a gamma curve of large shape')
    m = D('I', [1, 'zigzag', dict(q=1, r=.7)]); t = tags(m); k = np.arange(1, 2000001.); v = lambda k: 1 + .4 * (-1.)**k * k**-.7; h = 1 / (k * (k + 1)); A = ((v(k) + v(k + 1)) / 2 * h)[:1999].sum() + (1 + v(2000.)) / 4000      # the tail of an endless zigzag, summed
    c = np.abs(v(k) - v(k + 1)); s = ((v(k) + v(k + 1)) / 2)**(2 / 3) * c**(2 / 3) * h**(1 / 3); far = .8**(2 / 3) * 2000001.**-(.4 / 3) / (.4 / 3)
    close(t['J'], (s.sum() + far) / A**(4 / 3), 1e-3, 'J of an endless zigzag')
    t = tags(D('I', [1, 'normcut', dict(m=.5, s=.06)])); assert t['minf'] > 0 and t['rough'] == [] and t['rho'], 'tiny is not zero'
    a = C.study(D('H', [1, 'uniform', {}, 0., .37])); assert np.abs(a['Emin']).max() < 1e-9, 'the width that fits a jump'
    a = C.study(D('H', [.4, 'uniform', {}, 0., 2.], [.6, 'uniform', {}, 2., 8.])); hs = np.exp(np.arange(np.log(.1), np.log(.002), -2e-4)); L = []       # a jump, against a much finer list of widths
    for w in hs: p = np.diff(D('H', [.4, 'uniform', {}, 0., 2.], [.6, 'uniform', {}, 2., 8.]).cdf(np.arange(int(10 / w) + 2) * w)); L.append(a['f2'] + 1 / (1e6 * w) - (1 + 1e-6) * float(p @ p) / w)
    k = int(np.log(1.2) / 2e-4); q = np.r_[0, np.cumsum(L)]; close(a['E'][-1], ((q[k:] - q[:-k]) / k).min(), .01, 'E at a jump')


def curves():
    "V_n below the others, on two grids, the limit F, the loss formula and a simulated mean loss"
    m = D('I', [1, 'lines', dict(x=[0, 1], left=[.5, 1.5])]); o = C.study(m); t = Table(m)
    for c in ('E', 'Emin', 'D', 'G'): assert (o['V'] <= o[c] * 1.0005).all(), c
    close(C.best_partition(m, C.grid(m, t, 9000), 1e4, o['f2']), o['V'][4], 1e-3, 'V on a finer grid'); close(o['E'][-1] / o['V'][-1], 1.003 * o['F'], .01, 'limit of E/V')
    for dom, k in (('R', 'normal'), ('H', 'lomax')): q = C.study(D(dom, [1, k, PARAMS[k]])); assert (q['V'] <= q['E']).all(); close(q['E'][-1] / q['V'][-1], q['F'], .012, k)
    x = np.array([0, .3, .7, 1.]); n = 500; L = []
    for i in range(2000): N = np.histogram(m.sample(n, [i]), x)[0]; L.append(m.loss(x, N / n / np.diff(x), o['f2']))
    p = np.diff(m.cdf(x)); e = o['f2'] + (p / (n * np.diff(x)) - (1 + 1 / n) * p * p / np.diff(x)).sum() + 0; assert abs(np.mean(L) - e) < 4 * np.std(L) / 2000**.5, 'mean loss'
    s = D('R', [1, 'normal', {}]).sample(3, [7, 1]); print('sample', repr(s))


if __name__ == '__main__':
    for f in (parts, known, classes, regressions, curves): f(); print('ok', f.__name__, flush=True)
