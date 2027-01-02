"""unbounded: the questions of six other problems, met on [0,inf) and on the line. Card: cards/unbounded.md"""
from lib import *

RULE = lambda t: t['domain'] != 'I' and t['L2'] and (t['H1'] or t['BV'])      # the conditions of `unbounded` in Survey/Domains.lean
GOLD = (5**.5 - 1) / 2


def unit(d, *parts, J=.5):
    "the same density, stretched about 0 so that J has the given value. The loss then has the same limit for all"
    m = Density(d, *parts); s = tags(m)['J'] / J; return Density(d, *[[*p[:3], p[3] * s, p[4] * s, p[5]] for p in m.spec])
def again(m): return unit(m.domain, *m.spec)


# equal-vs-free: a narrow part, s times as narrow, with the share that makes F nearly as large as it can be
def share(s): return 1.2 * s**-.78
def peak(s): return Density('R', [1 - share(s), 'normal', {}, 0., 1.], [share(s), 'normal', {}, PLACE, 1 / s])
def drop(s): return Density('H', [1 - share(s), 'gamma', dict(a=1.), 0., 1.], [share(s), 'gamma', dict(a=1.), 0., 1 / s])
def lognormal(s): return Density('H', [1, 'lognormal', dict(s=s)])


# turns: bumps about 3 standard deviations apart, with slightly uneven distances and widths, so that no grid of equal bins fits them
def uneven(j): return float(3 * (j + .2 * (j * GOLD % 1))), float(.9 + .2 * ((j + 1) * GOLD % 1))
def modes(k): return unit('R', *[[1 / k, 'normal', {}, *uneven(j)] for j in range(k)])
def ripples(k): return unit('H', *[[float(np.exp(-2 * j / k)) * (1 if j else .5), 'folded', dict(c=uneven(j)[0] / uneven(j)[1]), 0., uneven(j)[1]] for j in range(k)])


# flat: a flat piece with probability q, and tails that start at its height
def mesa(q): a = q / (1 - q) * (np.pi / 2)**.5; return unit('H', [q, 'uniform', {}, 0., float(a)], [1 - q, 'halfnormal', {}, float(a), 1.])
def roof(q): a = q / (1 - q); return unit('R', [q, 'uniform', {}, -float(a), 2 * float(a)], [(1 - q) / 2, 'gamma', dict(a=1.), float(a), 1.], [(1 - q) / 2, 'gamma', dict(a=1.), -float(a), 1., True])


# jumps: pieces of height h on a smooth density, all jumps of the same size
def comb(d, body, k, lo, hi):
    "k jumps. On the half-line k is odd and the first piece starts at 0, so that end is no jump"
    g = .8 + .4 * (np.arange(k + 1) * GOLD % 1)                                              # uneven lengths
    if d == 'R': e = lo + (hi - lo) * np.r_[0., np.cumsum(g[:k - 1])] / g[:k - 1].sum(); on = [(e[i], e[i + 1]) for i in range(0, k, 2)]
    else: e = hi * np.r_[0., np.cumsum(g[:k])] / g[:k].sum(); on = [(e[i], e[i + 1]) for i in range(0, k, 2)]
    h = .25; return unit(d, [1, *body], *[[float(h * (b - a)), 'uniform', {}, float(a), float(b - a)] for a, b in on])


# stationary: f - f(x0) like |x - x0|^m
def peaked(m): return unit('R', [1, 'subbotin', dict(a=float(m))])
def terrace(m):
    "falls on [0,1] with a level point at 1/sqrt2 of order m, then an exponential tail that starts at the height reached"
    b = [1, 'bend', dict(c=PLACE, d=.25, m=float(m), slope=-.8, shape='inflection')]; e = float(Density('I', b).pdf(1.)); t = .5
    return unit('H', b, [e * t, 'gamma', dict(a=1.), 1., t])


def rows():
    a = 'unbounded: equal-vs-free'
    yield row('unb-normal', a + ', peak', 1.12, unit('R', [1, 'normal', {}]), 'one scale only: equal bins lose little', role='control')
    yield row('unb-expo', a + ', drop', 1.06, unit('H', [1, 'gamma', dict(a=1.)]), 'one scale only: equal bins lose little', role='control')
    for F in (1.5, 2., 3., 5., 8.):
        yield row(f'unb-peak-F{F:g}', a + ', peak', F, again(solve(peak, 'F', F, 4., 400.)), 'a narrow normal peak on the shoulder of a wide one: two scales on the line')
        yield row(f'unb-drop-F{F:g}', a + ', drop', F, again(solve(drop, 'F', F, 4., 400.)), 'a steep fall at 0, then a slow one: two scales and no turn')
    for F in (3., 8.): yield row(f'unb-lognormal-F{F:g}', a + ', lognormal', F, again(solve(lognormal, 'F', F, .5, 2.5)), 'all scales in one formula. Little mass is steep, so F shows late')
    a = 'unbounded: onset'
    yield row('unb-square', a, 23, unit('H', [1, 'beta', dict(a=1., b=3.)]), '3(1-x)^2 on the half-line: F = 1, so equal bins are best, and a bounded support that the rule is not told')
    yield use('unb-expo', a, 30)
    a = 'unbounded: turns'
    yield use('unb-normal', a + ', modes', 1)
    for k in (2, 4, 8, 16): yield row(f'unb-modes-{k}', a + ', modes', 2 * k - 1, modes(k), f'{k} bumps with dips between them on the line')
    for k in (2, 4, 8, 16): yield row(f'unb-ripples-{k}', a + ', ripples', 2 * k - 2, ripples(k), f'{k} bumps of falling height on the half-line, the first at 0')
    a = 'unbounded: flat'
    for q in (.25, .5, .75, .9, .97): yield row(f'unb-mesa-q{q:g}', a + ', mesa', q, mesa(q), 'a flat piece from 0 on, then a smooth fall')
    yield use('unb-peaked-1', a + ', roof', 0, role='control')
    for q in (.5, .9): yield row(f'unb-roof-q{q:g}', a + ', roof', q, roof(q), 'a flat piece in the middle, with a kink and an exponential tail on both sides')
    a = 'unbounded: jumps'
    for k in (2, 4, 8, 16): yield row(f'unb-comb-{k}', a + ', line', k, comb('R', ('normal', {}), k, -1.5, 1.5), f'{k} jumps of one size on a normal density')
    for k in (1, 3, 9): yield row(f'unb-steps-{k}', a + ', half-line', k, comb('H', ('gamma', dict(a=1.)), k, 0., 2.), f'{k} jumps of one size on an exponential density')
    a = 'unbounded: stationary'
    yield row('unb-peaked-1', a + ', peak', 1, peaked(1), 'a sharp peak, so no stationary point', role='control')
    yield use('unb-normal', a + ', peak', 2)
    for m in (4, 8): yield row(f'unb-peaked-{m}', a + ', peak', m, peaked(m), f'a peak of order {m}')
    yield row('unb-terrace-1', a + ', terrace', 1, terrace(1), 'a fall without a level point', role='control')
    for m in (2, 4, 8): yield row(f'unb-terrace-{m}', a + ', terrace', m, terrace(m), f'a fall with one level point of order {m} inside')
