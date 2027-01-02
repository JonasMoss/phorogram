"""tails: how does the number of bins depend on the tail? Card: cards/tails.md"""
from lib import *
from unbounded import unit, again

TAILS = [('lighter', None), ('exponential', None), ('a=1', 1.), ('a=0.25', .25), ('p=4', 4.), ('p=2', 2.), ('p=1.5', 1.5), ('p=1.25', 1.25)]          # power a, or 1/(x log^p x)


def half(t, v, s):
    k, a = {'l': ('halfnormal', {}), 'e': ('gamma', dict(a=1.)), 'a': ('lomax', dict(a=v)), 'p': ('logtail', dict(p=v))}[t[0]]
    return Density('H', [.7, 'halfnormal', {}], [.3, k, a, 0., s])
def line(t, v, s):
    if t[0] == 'p': return Density('R', [.7, 'normal', {}], [.15, 'logtail', dict(p=v), 0., s], [.15, 'logtail', dict(p=v), 0., s, True])
    k, a = {'l': ('normal', {}), 'e': ('subbotin', dict(a=1.)), 'a': ('student', dict(v=v))}[t[0]]; return Density('R', [.7, 'normal', {}], [.3, k, a, 0., s])


def spread(make, F=1.28):
    "the scale of the tail part at which F has the given value. F first falls with the scale and then grows, and we take the second branch"
    S = np.geomspace(.1, 300, 40); i = int(np.argmin([tags(make(s))['F'] for s in S])); return again(solve(make, 'F', F, S[i], 300.))


def rows():
    for name, make in (('half-line', half), ('line', line)):
        for t, v in TAILS:
            what = f'tail {t}, lighter than every exponential' if t == 'lighter' else 'an exponential tail' if t == 'exponential' else f'power tail x^(-1-{v:g})' if t[0] == 'a' else f'tail 1/(x log^{v:g} x)'
            yield row(f'tails-{"H" if make is half else "R"}-{t.replace("=", "")}', name, t, spread(lambda s: make(t, v, s)), f'a fixed body and a share 0.3 with {what}. Same F, same J', role='series' if v else 'control')
    yield row('tails-cauchy', 'named', 'a=1', unit('R', [1, 'student', dict(v=1.)]), 'the limits for the number of bins are in Lean for this density by name')
    yield row('tails-gamma0.7', 'named', 'exponential', Density('H', [1, 'gamma', dict(a=.7)]), 'the limits for the number of bins are in Lean by name, although J is infinite because of the pole')
    yield row('tails-log1.25', 'named', 'p=1.25', unit('H', [1, 'logtail', dict(p=1.25)]), 'the whole density is tail, so the order n^(1/p) shows at the smallest n')
