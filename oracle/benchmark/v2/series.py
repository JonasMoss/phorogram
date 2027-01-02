"""The densities that version 2 adds, in nine problems. By an AI agent. No human has read this.     python3 series.py [problem ...]   prints U_1, U_3 and their ratio at n = 10^4
python3 series.py build   writes catalogue.json and members.tsv
One card per problem in cards/. Ids and series are for ever, and no series gets new members."""
import sys, time
from lib2 import *
from parts2 import apart, partner
from lib import ramp, row
LEVEL = 1e-3              # U_1 at n = 10^4 in the matched series
GOLD = 2**-.5


def order():
    for k in (2, 3, 4, 6): yield row(f'order-waves-{k}', 'waves', k, match(lambda a: Density('I', [1., 'wave', dict(k=k, a=a)]), 1.25 * LEVEL, .01, 1.), f'{k} equal waves, as high as needed for the same loss of the best lines')
    for s in (.065, .04, .02, .01): yield row(f'order-bell-{s:g}', 'bell', s, match(lambda w: Density('I', [1 - w, 'uniform', {}], [w, 'normcut', dict(m=.5, s=s)]), 2.1 * LEVEL, .005, .999), f'a normal curve of standard deviation {s:g} on a flat floor, as high as needed for the same loss of the best lines')


def smoothness():
    bins = lambda m: at(m, 1e4, (0,)); level = bins(Density('I', [.5, 'uniform', {}], [.5, 'power', dict(e=1.), GOLD, 1 - GOLD]))
    for e in (1., 1.5, 2., 2.5, 3., 3.5): yield row(f'smoothness-{e:g}', 'one rough point', e, match(lambda w: Density('I', [1 - w, 'uniform', {}], [w, 'power', dict(e=e), GOLD, 1 - GOLD]), level, .05, .95, number=bins), f'flat, and from one point on like the power {e:g} of the distance. All have the same loss of the best histogram')
    yield row('smoothness-none', 'control', INF, match(lambda w: Density('I', [1 - w, 'uniform', {}], [w, 'rise', dict(c=.9, s=.05)]), level, .05, .95, number=bins), 'flat, and then a rise without any rough point', role='control')


def ends():
    for j in range(5): yield row(f'ends-slope-{j}', 'slope', j / 16, Density('I', [1., 'wave', dict(k=1, a=.8, phase=j / 16)]), f'one wave, moved around the circle by {j}/16, which changes the slope at the ends and nothing inside')
    for e in (.5, 1., 1.5, 2., 3.): yield row(f'ends-zero-{e:g}', 'zero', e, match(lambda b: Density('I', [1., 'beta', dict(a=1 + e, b=float(b))]), LEVEL, 3., 60.), f'zero at the left end, like the power {e:g} of the distance, and smooth elsewhere')


def one_bandwidth():
    "one normal curve has the least F_2 here. The level is twice J_2 of the wide curve"
    J = lambda m: curvature(m, 2)[0]; level = 2 * J(Density('I', [1., 'normcut', dict(m=.35, s=.13)]))
    yield row('scales-one', 'control', 0., match(lambda s: Density('I', [1., 'normcut', dict(m=.35, s=s)]), level, .02, .1, number=J), 'one normal curve, for which one bandwidth is nearly right everywhere', role='control')
    for s in (.05, .035, .02, .01, .005, .002, .0008): yield row(f'scales-{s:g}', 'two scales', s, match(lambda w: Density('I', [1 - w, 'normcut', dict(m=.35, s=.13)], [w, 'normcut', dict(m=.75, s=s)]), level, .002, .95, number=J), f'two normal curves, of standard deviation 0.13 and {s:g}. All are equally hard for a kernel with the best local bandwidths')


def log_poles():
    for g in (.5, 1., 2.): yield row(f'log-end-{g:g}', 'end', g, Density('I', [1., 'logpole', dict(g=g)]), f'a logarithmic pole at 0, of power {g:g}: weaker than every power of x')
    for g in (.5, 1., 2.): yield row(f'log-inside-{g:g}', 'inside', g, match(lambda w: Density('I', [1 - w] + ramp()[1:], *([w / 2, 'logpole', dict(g=g, k=2), GOLD, .25, f] for f in (False, True))), LEVEL, .001, .9), f'a logarithmic pole of power {g:g} on a line, seen from both sides')
    yield row('log-none-end', 'control', 0., Density('I', [1., 'expcut', dict(r=3.)]), 'falls from the left end like a logarithmic pole, but is bounded', role='control')
    yield row('log-none-inside', 'control', 0., match(lambda w: Density('I', [1 - w] + ramp()[1:], [w, 'bump', {}, GOLD, .25]), LEVEL, .001, .99), 'a smooth bump of the same width in place of the logarithmic pole', role='control')


def look_alike():
    for b, first in ((.2, 200), (.4, 100)):
        pole = Density('I', [1., 'purepole', dict(b=b)]); yield row(f'look-{b:g}-pole', f'pole {b:g}', INF, pole, f'a pole of order {b:g} at 0')
        for n in (first, 1e3, 1e4, 1e5, 1e6): d = partner(n, pole, lambda d: Density('I', [1., 'pureshift', dict(b=b, d=d)])); yield row(f'look-{b:g}-{n:.0e}'.replace('e+0', 'e'), f'pole {b:g}', float(n), Density('I', [1., 'pureshift', dict(b=b, d=float(d))]), f'bounded. No test can tell it from the pole of order {b:g} before n is about {n:.0f}')


def two_terms(b=.3):
    for k in (.15, .5, 1.):
        yield row(f'terms-minus-{k:g}', 'falling second term', k, Density('I', [1., 'twoterm', dict(b=b, c=-.8, k=k)]), f'a pole times 1 - 0.8 x^{k:g}, so the pure power holds only near 0')
        j = k - b; second = ['uniform', {}] if abs(j) < 1e-12 else ['power', dict(e=j)] if j > 0 else ['purepole', dict(b=-j)]; yield row(f'terms-plus-{k:g}', 'rising second term', k, Density('I', [1 / (1 - b), 'purepole', dict(b=b)], [4 / (1 - b + k), *second]), f'a pole times 1 + 4 x^{k:g}, so the pure power holds only near 0')


def pole_domain():
    for d, known in (('I', 'known'), ('R', 'unknown')):
        for b in (.1, .2, .3, .4): yield row(f'poledomain-{b:g}-{d}', known, b, Density(d, [1., 'beta', dict(a=1 - b, b=6.)]), f'a pole of order {b:g} at the left end and a smooth right end, ' + ('on its interval' if d == 'I' else 'told that the domain is the line'))


def drawn(seed):
    """a random density with poles. 1 to 3 poles, each of them t^-b (1-t)^(c-1) with b uniform on [.05,.45] and c on [5.5,8], on one side or on both, and 1 to 4 smooth bumps, beta densities with parameters
    uniform on [3,9]. Places are uniform, widths log-uniform on [.05,1] and cut at the ends of [0,1], and weights Dirichlet with parameter 1.5. A third of the poles are put at an end"""
    r = np.random.default_rng([2027, 2, seed]); P = []; f = lambda z: float('%.3g' % z); wide = lambda: np.exp(r.uniform(np.log(.05), 0))
    for _ in range(r.integers(1, 4)):
        q = dict(a=f(1 - r.uniform(.05, .45)), b=f(r.uniform(5.5, 8))); u = r.uniform(); x = 0. if u < 1 / 6 else 1. if u < 1 / 3 else f(r.uniform(.02, .98)); sides = [False, True] if r.uniform() < .5 else [bool(r.uniform() < .5)]; sides = [False] if x == 0 else [True] if x == 1 else sides; g = wide()
        P.append([['beta', q, x, f(min(g, x if s else 1 - x) * .999), s] for s in sides])
    for _ in range(r.integers(1, 5)): g = wide(); x = r.uniform(0, 1 - g); P.append([['beta', dict(a=f(r.uniform(3, 9)), b=f(r.uniform(3, 9))), f(x), f(g * .99), False]])
    w = r.dirichlet(np.full(len(P), 1.5)); return Density('I', *([f(v / len(Q)), *q] for v, Q in zip(w, P) for q in Q))
def drawn_poles():
    for s in range(1, 13): yield row(f'drawnpole-{s}', 'drawn', s, drawn(s), f'poles and bumps at random: the seed {s}, not a person, chose them')


PROBLEMS = {f.__name__.replace('_', '-'): f for f in (order, smoothness, ends, one_bandwidth, log_poles, look_alike, two_terms, pole_domain, drawn_poles)}
def build():
    "catalogue.json and members.tsv"
    import json, multiprocessing
    from build import show
    with multiprocessing.Pool(2) as pool: R = dict(zip(PROBLEMS, pool.map(collect, PROBLEMS, chunksize=1)))
    dens = {r['id']: dict(r['density'], why=r['why'], special=False) for p in R for r in R[p]}; assert len(dens) == sum(map(len, R.values()))
    with open(os.path.join(HERE, 'catalogue.json'), 'w') as f: f.write('{\n' + ',\n'.join(f'{json.dumps(i)}: {json.dumps(d)}' for i, d in dens.items()) + '\n}\n')
    with open(os.path.join(HERE, 'members.tsv'), 'w') as f: f.write('problem\tid\trole\tseries\tvalue\tbreaks\n' + ''.join('\t'.join([p, r['id'], r['role'], r['series'], show(r['value']), r['breaks'] or '']) + '\n' for p in R for r in R[p]))
    print(len(dens), 'densities')
def collect(p): return [dict(r, density=r['density'].json()) for r in PROBLEMS[p]()]


if __name__ == '__main__':
    if sys.argv[1:] == ['build']: build(); sys.exit()
    for p in sys.argv[1:] or PROBLEMS:
        for r in PROBLEMS[p]():
            a, b = at(r['density'], 1e4, (1, 3)); print(f"{p:14}{r['id']:20}{r['value']:<8.4g} U1 {a:.3e}  U1/U3 {a / b:.2f}  ", [[round(q[0], 4), q[1], {k: float('%.3g' % v) for k, v in q[2].items() if np.isscalar(v)}] for q in r['density'].spec][:3], flush=True)
