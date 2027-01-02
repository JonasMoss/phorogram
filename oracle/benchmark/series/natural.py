"""natural: shapes like those of real data. No factor moves. Card: cards/natural.md
`drawn` are mixtures drawn with fixed seeds: nobody chose how they look"""
from lib import *

def N(w, m, s): return [w, 'normcut', dict(m=m, s=s)]                      # a normal curve cut to [0,1]
def B(w, a, b, flip=False): return [w, 'beta', dict(a=a, b=b), 1. if flip else 0., 1., flip]
def G(w, mean, sd): a = (mean / sd)**2; return [w, 'gamma', dict(a=a), 0., mean / a]         # a gamma curve with this mean and sd
def L(w, median, s, start=0.): return [w, 'lognormal', dict(s=s), start, median]
def Z(w, m, s): return [w, 'normal', {}, m, s]

UNIT = dict(
    share=([B(1, 2., 9.)], 'a small share, such as the part of income spent on one thing'),
    turnout=([B(.75, 18., 8.), B(.25, 9., 9.)], 'election turnout by district: one mode with a shoulder'),
    opinion=([B(.38, 2., 8.), B(.34, 2., 8., True), B(.28, 7., 7.)], 'opinions on a scale: two camps and a middle'),
    pvalues=([[.7, 'uniform', {}], B(.3, .7, 6.)], 'p-values: most hypotheses are true, the others pile up at 0. A pole of order 0.3'),
    pvalues_few=([[.95, 'uniform', {}], B(.05, .8, 40.)], 'p-values with few false hypotheses: a narrow pole on a uniform density'),
    bathtub=([B(.5, .85, 4.), B(.35, .8, 5., True), [.15, 'uniform', {}]], 'shares that are often near 0 or 1: a pole at each end'),
    scores=([B(.85, 7., 3.5), B(.15, 3., 9.)], 'exam scores: most pass, and a small group does badly'),
    threshold=([B(.93, 6., 5.), [.07, 'expcut', dict(r=3.), .5, .12]], 'scores with a pass mark at 0.5: too many just above it, so f jumps there'),
    commute=([[.2, 'uniform', {}], N(.3, .33, .035), N(.18, .52, .1), N(.32, .71, .055)], 'trips by time of day: two rush hours'),
    night=([[.1, 'uniform', {}], N(.5, .62, .16), N(.3, .88, .05), N(.1, .02, .04)], 'use of electricity by time of day: a plateau, an evening peak and a deep night'),
    season=([[.7, 'wave', dict(k=1, a=.6, phase=.1)], [.3, 'wave', dict(k=2, a=.7, phase=.35)]], 'time of year: one large and one small season'),
    ages=([[.86, 'rise', dict(c=.28, s=.06), 1., 1., True], N(.09, .55, .05), N(.05, .3, .03)], 'ages in a population: flat, two large cohorts, then a fall'),
    grey=([N(.34, .22, .05), N(.4, .55, .11), N(.14, .85, .03), [.12, 'uniform', {}]], 'grey levels of a picture: dark ground, an object and a bright sky'),
    saturated=([N(.75, .45, .18), [.25, 'expcut', dict(r=12.), 1., 1., True]], 'readings that pile up just below the largest value the device can show'),
    gc=([N(.6, .41, .035), N(.3, .49, .05), N(.1, .6, .06)], 'GC content of pieces of a genome: a peak leaning to the right'),
    traffic=([N(.55, .68, .06), N(.3, .55, .1), N(.15, .2, .07)], 'speed on a motorway: free traffic and a queue'),
)
HALF = dict(
    income=([L(.97, 1., .55), [.03, 'lomax', dict(a=2.5), 0., 3.]], 'incomes: a lognormal body and a tail like a power'),
    income_two=([L(.6, 1., .35), L(.4, 2.6, .45)], 'incomes of two groups, part time and full time'),
    minimum_wage=([L(.9, 1.3, .5), [.1, 'gamma', dict(a=1.), .8, .07]], 'wages with many just above the lowest legal one: a jump at 0.8'),
    waiting=([G(.36, 54., 6.), G(.64, 80., 6.)], 'waiting times with a short and a long kind, as between eruptions of a geyser'),
    reaction=([L(.93, .22, .4, .18), [.07, 'gamma', dict(a=1.), .18, .6]], 'reaction times: nothing before 0.18 seconds, then a steep rise and a long tail'),
    gaps=([[.75, 'gamma', dict(a=.8), 0., 1.], [.25, 'gamma', dict(a=1.), 0., 8.]], 'times between events that come in bursts: a pole at 0 and a second, slower scale'),
    rain=([[1, 'gamma', dict(a=.65), 0., 9.]], 'rain on wet days: a pole of order 0.35 at 0'),
    lifetime=([[.04, 'weibull', dict(k=.8), 0., 3.], G(.06, 30., 12.), [.9, 'weibull', dict(k=8.), 0., 85.]], 'length of life: early deaths, accidents, old age'),
    claims=([[.9, 'loglogistic', dict(c=2.5), 0., 1.], L(.1, 12., .3)], 'insurance claims: small ones, and a second group that is ten times as large'),
    weight=([G(.48, 64., 9.), G(.47, 80., 10.), L(.05, 110., .15)], 'weights of adults: two groups that overlap, and some heavy'),
    price=([L(.72, 15., .7), *[[w, 'bump', {}, c, .25] for w, c in ((.08, 10.), (.06, 15.), (.08, 20.), (.03, 25.), (.03, 30.))]], 'prices: a smooth body, and narrow peaks at round numbers'),
    files=([L(.45, 1., 1.), L(.35, 30., .6), L(.2, 400., .5)], 'sizes of files: three kinds, each ten times or more as large as the one before'),
    city=([[1, 'lomax', dict(a=1.2), 0., 1.]], 'sizes of towns: a power tail of order 1.2'),
    distance=([G(.5, 1.2, .5), G(.35, 6., 3.), G(.15, 30., 12.)], 'lengths of trips: on foot, by car, by train'),
)
LINE = dict(
    height=([Z(.5, 0., 1.), Z(.5, 1.9, 1.08)], 'heights of men and women: nearly flat on top'),
    returns=([[1, 'student', dict(v=3.5), .05, .7]], 'daily returns of a share: heavy tails'),
    returns_mixed=([Z(.72, .05, .6), Z(.22, 0., 1.5), Z(.06, -.6, 4.)], 'returns in calm and wild months, with the bad ones to the left'),
    outliers=([Z(.95, 0., 1.), Z(.05, 1., 9.)], 'measurements, one in twenty of them wrong'),
    log_wealth=([[.85, 'logistic', {}, 2., .7], Z(.15, -2.5, 1.6)], 'log wealth: a body and a long left side'),
    late=([[.9, 'gamma', dict(a=5.), 4., .8, True], Z(.1, -5., 1.5)], 'a skew density with the steep side to the right'),
    marker=([Z(.86, 0., 1.), Z(.14, 3.4, .8)], 'a blood marker in healthy and ill people'),
    genes=([Z(.35, -3., .7), Z(.5, 1.5, 1.8), Z(.15, 5., 1.)], 'log expression of genes: silent, usual and very active'),
    galaxies=([Z(.09, -11., .5), Z(.48, -.9, .9), Z(.36, 2.4, 1.1), Z(.07, 12., .9)], 'speeds of galaxies: two clusters side by side and two far away'),
    temperature=([Z(.45, -5., 4.5), Z(.35, 9., 3.5), Z(.2, .5, 1.)], 'temperatures over a year, with many days just above freezing'),
    arrival=([[.75, 'subbotin', dict(a=1.), 0., 1.2], [.25, 'gamma', dict(a=2.), 0., 6.]], 'how late trains are: a sharp peak at 0 and a tail to the right'),
    forecast=([[.8, 'subbotin', dict(a=1.3), 0., 1.], Z(.2, 2., 2.5)], 'errors of a forecast that is often too low'),
)


def drawn(d, k, seed):
    "k normal (or, on the half-line, gamma) curves with random places, widths and masses"
    r = np.random.default_rng([2027, 'IHR'.index(d), k, seed]); w = r.dirichlet(np.full(k, 1.5)); c = r.uniform(size=k); s = np.exp(r.uniform(np.log(.02), np.log(.25), k)) * (3 / (k + 2))**.5; P = []
    for a, m, v in zip(w, c, s):
        a, m, v = (float('%.3g' % z) for z in (a, m, v)); P.append(N(a, m, v) if d == 'I' else Z(a, round(10 * m, 3), round(10 * v, 3)) if d == 'R' else G(a, float(np.exp(3 * m)), float(np.exp(3 * m) * min(2.5 * v, .9))))
    return Density(d, *P)


def rows():
    for s, d, T in (('on [0,1]', 'I', UNIT), ('half-line', 'H', HALF), ('line', 'R', LINE)):
        for name, (P, why) in T.items(): yield row('like-' + name.replace('_', '-'), s, name.replace('_', ' '), Density(d, *P), why)
    for d, s in (('I', 'on [0,1]'), ('H', 'half-line'), ('R', 'line')):
        for k in (2, 4, 7, 12):
            for seed in range(1, 4 if d == 'I' else 3): yield row(f'drawn-{d}-{k}-{seed}', f'drawn, {s}', k, drawn(d, k, seed), f'{k} random curves added up: the seed {seed}, not a person, chose them')
