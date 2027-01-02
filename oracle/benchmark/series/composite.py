"""composite: several features in one density. Every possible pair of levels occurs at least twice, in different families. Card: cards/composite.md

    python3 series/composite.py     searches the pool again and prints CHOSEN and the table of pairs (some minutes). The last of CHOSEN was added by hand
"""
import itertools, os, sys
if __name__ == '__main__': sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from lib import *

CHOSEN = [6, 11, 14, 24, 318, 837, 47, 35, 873, 3, 173, 454, 18, 80, 646, 39, 264, 775, 1034, 8, 117, 221, 326, 472, 492, 501, 139, 50, 142, 236,
          288, 257, 277, 291, 523, 571, 648, 70, 138, 183, 188, 216, 437, 440, 491, 757, 27, 48, 53, 73, 88, 97, 129, 152, 156, 172, 185, 322, 538, 1285, 1016]
LEVELS = dict(rough=['smooth', 'cusp', 'jump', 'pole', 'steep pole'], price=['low', 'middle', 'high'], room=['little', 'middle', 'much'],
              flat=['none', 'some', 'most'], place=['dyadic', 'rational', 'other'], tail=['bounded', 'light', 'power', 'log'])
PLACES = dict(dyadic=[.5, .25, .75, .375], rational=[1 / 3, 2 / 3, .6, .4], other=[2**-.5, 5**-.5, 7**-.5])
SHARP = dict(cusp=[.2, .35, .45], pole=[.1, .15, .2], steep=[.3, .35, .4])


def draw(seed):
    "one density of the pool, all from short lists of round numbers: (family, place, density), or None if the parts do not fit"
    g = np.random.Generator(np.random.PCG64(seed)); pick = lambda a: a[int(g.integers(len(a)))]
    dom = pick(['I', 'I', 'H', 'R']); place = pick(list(PLACES)); c = pick(PLACES[place]); w = pick([.03, .05, .1, .2, .4]); b = pick([.1, .2, .5, 1., 1.5])
    kind = pick(['none', 'cusp', 'jump', 'pole', 'steep'] if dom == 'I' else ['none', 'cusp', 'jump']); many = pick([0, 0, 1, 2, 5, 12, 25]); parts = []; free = lambda x, r: True
    if dom == 'I':
        base = pick(['uniform', 'slope', 'exponential', 'terrace', 'zero'] if kind in ('none', 'cusp') else ['uniform', 'slope', 'exponential', 'terrace']); q = pick([.2, .3, .45, .6])
        back = dict(uniform=[['uniform', {}]], slope=[['lines', dict(x=[0., 1.], left=[1 - b / 2, 1 + b / 2])]], exponential=[['expcut', dict(r=pick([.3, 1., 2., 4.]))]],
                    terrace=[['lines', dict(x=[0., (1 - q) / 2, (1 + q) / 2, 1.], left=[1 - b / 2, 1., 1., 1 + b / 2])]], zero=[])[base]; span, unit = (0., 1.), 1.
        if base == 'zero': e = pick(SHARP['cusp']); kind = 'cusp'; back = [['power', dict(e=e), c, 1 - c], ['power', dict(e=e), c, c, True]]; free = lambda x, r: abs(x - c) > r
    else:
        half = [['gamma', dict(a=1.)], ['gamma', dict(a=3.)], ['halfnormal', {}], ['lognormal', dict(s=.8)], ['lomax', dict(a=1.)], ['lomax', dict(a=3.)], ['logtail', dict(p=2)], ['logtail', dict(p=4)]]
        full = [['normal', {}], ['logistic', {}], ['subbotin', dict(a=1.)], ['student', dict(v=1)], ['student', dict(v=3)], ['two logtails', dict(p=3)]]
        k, par = pick(half if dom == 'H' else full); base = k; q = pick([0, 0, .3, .6, .8]); u = pick([1., 3.]) if q else 0.
        if k == 'two logtails': back = [['logtail', par, u / 2, 1.], ['logtail', par, -u / 2, 1., True]]
        elif q and dom == 'R': k = dict(normal='halfnormal', logistic='gamma', subbotin='gamma', student='lomax')[k]; par = dict(halfnormal={}, gamma=dict(a=1.), lomax=dict(a=float(par.get('v', 1))))[k]; back = [[k, par, u / 2, 1.], [k, par, -u / 2, 1., True]]
        else: back = [[k, par, u, 1.]]
        span, unit = ((0., 3.) if dom == 'H' else (-2., 2.)), 1.; c = span[0] + c * (span[1] - span[0]); place = 'none'
        if q: back = [[(1 - q) / len(back), *p] for p in back] + [[q, 'uniform', {}, 0. if dom == 'H' else -u / 2, u]]; base += ' with a plateau'
    if not isinstance(back[0][0], float): m = [1 - c, c] if base == 'zero' and dom == 'I' else [1 / len(back)] * len(back); back = [[x, *p] for x, p in zip(m, back)]
    r = pick([.02, .05, .1, .2, .4]) * (span[1] - span[0]); left, right = c - span[0], span[1] - c; used = 0.
    if kind != 'none' and base != 'zero':
        two = pick([True, False]); two = kind == 'cusp' or (two and kind != 'jump'); r = min(r, .9 * right, .9 * left if two else r); used = w
        if 2 * w / r * (span[1] - span[0]) < .5: return None                        # too faint
        part = dict(cusp=['cusp', dict(e=pick(SHARP['cusp']))], jump=['cusp', dict(e=1.)], pole=['pole', dict(b=pick(SHARP['pole']))], steep=['pole', dict(b=pick(SHARP['steep']))])[kind]
        parts += [[w / 2, *part, c, r], [w / 2, *part, c, r, True]] if two else [[w, *part, c, r]]
    v = pick([.01, .03, .1, .3]); s = pick([.01, .016, .03, .08]) * (span[1] - span[0])
    for i in range(many):
        x = span[0] + (span[1] - span[0]) * ((i + .5) / many + .1 * float(g.uniform(-1, 1)) / many); x = round(x, 3)
        if not (span[0] <= x - s and x + s <= span[1]) or not free(x, s): return None
        parts.append([v / many, 'bump', {}, x, s])
    used += v * (many > 0); parts = [[(1 - used) * p[0], *p[1:]] for p in back] + parts
    if used >= .95: return None
    return f"{base}, {'zero' if base == 'zero' else kind}", place if kind != 'none' and dom == 'I' else 'none', Density(dom, *parts)


def levels(t, V, E, s, place):
    "the six levels. price and room at n = 10^4"
    cut = lambda x, a, b, names: names[int(x > a) + int(x > b)]
    return dict(rough='steep pole' if t['beta'] >= .25 else 'pole' if t['beta'] > 0 else 'jump' if t['jumps'] else 'smooth' if t['H1'] else 'cusp', price=cut(E / V, 1.5, 4, LEVELS['price']), room=cut(s, 5, 15, LEVELS['room']),
                flat='none' if t['flat'] == 0 else 'some' if t['flat'] <= .5 else 'most', place=place, tail='bounded' if t['domain'] == 'I' else 'log' if isinstance(t['tail'], tuple) else 'power' if isinstance(t['tail'], float) else 'light')


def impossible(a, b):
    "pairs that cannot be, by definition or because we have no theorem there. a and b are (factor, level)"
    for x, y in ((a, b), (b, a)):
        if x[0] == 'place' and (y == ('rough', 'smooth') or (y[0] == 'tail' and y[1] != 'bounded')): return True     # the place is that of a rough point in [0,1]
        if x[0] == 'tail' and x[1] != 'bounded' and y in (('rough', 'pole'), ('rough', 'steep pole')): return True   # no limit theorem for poles on unbounded domains
    return False


PAIRS = [p for f, g in itertools.combinations(LEVELS, 2) for p in itertools.product([(f, x) for x in LEVELS[f]], [(g, x) for x in LEVELS[g]]) if not impossible(*p)]


def by_hand():
    "six densities for the pairs that the pool does not reach: a steep pole or a jump that equal bins do not notice yet, and poles or nothing beside much flat mass"
    flat = lambda q, b: ['lines', dict(x=[0., (1 - q) / 2, (1 + q) / 2, 1.], left=[1 - b / 2, 1., 1., 1 + b / 2])]
    pole = lambda b, w, c, r: [[w / 2, 'pole', dict(b=b), c, r], [w / 2, 'pole', dict(b=b), c, r, True]]; D = lambda *p: Density('I', *p)
    yield 'slope, steep', 'other', D([.98, *ramp(1.5)[1:]], *pole(.3, .02, PLACE, .25))
    yield 'exponential, steep', 'rational', D([.99, 'expcut', dict(r=2.)], *pole(.35, .01, 1 / 3, .1))
    yield 'wide terrace, pole', 'other', D([.9, *flat(.8, 1.)], *pole(.15, .1, PLACE, .05))
    yield 'wide terrace, steep', 'dyadic', D([.9, *flat(.8, 1.)], *pole(.35, .1, .25, .05))
    yield 'wide terrace, none', 'none', D([1., *flat(.6, .1)])
    yield 'slope, jump', 'other', D([.98, *ramp(1.5)[1:]], [.02, 'cusp', dict(e=1.), PLACE, .25])


def rows():
    for i, (fam, place, d) in enumerate(by_hand()): yield row(f'mix-hand-{i + 1}', fam, place, d, 'several features at once, for the pairs of levels on the card', role='composite')
    for seed in CHOSEN:
        fam, place, d = draw(seed); yield row(f'mix-{seed}', fam, place, d, 'several features at once, for the pairs of levels on the card', role='composite')


def look(seed):
    import curves as C
    a = draw(seed)
    if a is None: return None
    C.NS = np.array([1e4]); fam, place, d = a; o = C.study(d, tree=False); return None if o['J'] == 0 else (seed, fam, levels(o, o['V'][0], o['E'][0], o['s_n'][0], place))


def search(pool):
    import multiprocessing
    with multiprocessing.Pool(4) as P: R = [r for r in P.map(look, range(pool), chunksize=10) if r]
    has = {r[0]: [p for p in PAIRS if all(r[2].get(f) == x for f, x in p)] for r in R}; fam = {r[0]: r[1] for r in R}; got = {p: set() for p in PAIRS}; out = []
    while True:             # the density that helps most pairs which lack a second family
        gain = {s: sum(len(got[p]) < 2 and fam[s] not in got[p] for p in h) for s, h in has.items()}; s = max(gain, key=lambda s: (gain[s], -s))
        if gain[s] == 0: break
        out.append(s)
        for p in has[s]: got[p].add(fam[s])
    return R, out, got


if __name__ == '__main__':
    R, out, got = search(int(sys.argv[1]) if len(sys.argv) > 1 else 1500); print(len(R), 'in the pool,', len(PAIRS), 'pairs\nCHOSEN =', out, len(out))
    for p, f in got.items():
        if len(f) < 2: print(len(f), p)
