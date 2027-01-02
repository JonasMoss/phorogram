"""The verdicts on the predictions, by the table in SPEC.md. By an AI agent.    python3 judge.py

Reads results/*.npz. Each line: what is compared, the ratio, its standard error on the log scale, the threshold, and the verdict."""
import glob, math, os
import numpy as np
from lib import HERE
import bench
S = {}                                                                      # (id, n) -> means in units, covariance, medians, by rule


def read():
    for f in sorted(glob.glob(HERE + '/results/*.npz')):
        part = os.path.basename(f)[:-4]
        if part[0] in 'vn': continue
        Z = np.load(f); r = [int(k) for k in Z['rules']]
        for i, (id, n) in enumerate(zip(Z['id'], Z['n'])):
            S.setdefault((str(id), int(n)), []).append((int(Z['count'][i]), {k: j for j, k in enumerate(r) if not np.isnan(Z['mean'][i, j])}, Z['mean'][i] / Z['unit'][i], Z['cov'][i], Z['unit'][i], Z['median'][i] / Z['unit'][i]))


def get(id, n, rules):
    "means of Q and the covariance matrix of these means, from the run with the most samples that has all rules"
    c, at, m, C, u, _ = most(id, n, rules); j = [at[r] for r in rules]; return m[j], C[np.ix_(j, j)] / c, u
def most(id, n, rules): return max((s for s in S[id, n] if all(r in s[1] for r in rules)), key=lambda s: s[0])
def median(id, n, r): s = most(id, n, [r]); return math.log(s[5][s[1][r]])
def log_mean(parts):
    "parts: (log ratio, its variance), independent of each other. Their mean and its standard error"
    a = np.array(parts, float); return a[:, 0].mean(), math.sqrt(a[:, 1].sum()) / len(a)
def ratio(id, n, r, s): m, C, _ = get(id, n, [r, s]); g = np.array([1 / m[0], -1 / m[1]]); return math.log(m[0] / m[1]), float(g @ C @ g)
def level(id, n, r, unit=None): m, C, u = get(id, n, [r]); return math.log(m[0] * u / (unit or u)), C[0, 0] / m[0]**2
def minus(a, b): return a[0] - b[0], a[1] + b[1]


def line(no, what, parts, t, above):
    "verdict on the geometric mean against the threshold t, and at half and at double its distance from 1"
    x, se = log_mean(parts); v = lambda t: 'not clear' if abs(x - math.log(t)) < 2 * se else 'held' if (x > math.log(t)) == above else 'failed'
    w = '' if t == 1 else '  at ' + ', '.join(f'{u:.3g}: {v(u)}' for u in (1 + (t - 1) / 2, 1 + 2 * (t - 1)) if u > 0); print(f'{no:>2}  {what:<58} {math.exp(x):8.3g} (se {se:.3f})  {"above" if above else "below"} {t:<5} {v(t)}{w}'); return v(t)
def by_median(no, x, t, above, verdict):
    "rule 6 can have very rare and very large losses, so its verdicts need the medians to agree"
    v = 'held' if (np.mean(x) > math.log(t)) == above else 'failed'; print(f'{no:>2}    the same with medians: {math.exp(np.mean(x)):.3g} {v}. Together: {verdict if v == verdict else "not clear"}')
def best(id, n, r, others):
    "rule r over the least of the others for this density, with the covariance to that one"
    m, _, _ = get(id, n, others); return ratio(id, n, r, others[int(np.argmin(m))])


def main():
    N = 10**5; q = lambda p, s: [r['id'] for r in bench.select(p, series=s) if r['role'] == 'series']; emin = lambda id: bench.curve(id, 'Emin')[6]
    line(1, 'cross-validation / best fixed number, arm 1', [level(i, N, 2, emin(i)) for i in q('equal-choice', 'u, round peak') + q('equal-choice', 'u, sharp peak')], 1.15, False)
    line(1, 'AIC / best fixed number, rho=0.45', [level(i, N, 3, emin(i)) for i in ('spike-rho0.45', 'exp-rho0.45')], 1.5, True)
    for r in range(1, 6): line(2, f'rule {r} / smooth pilot, bump-F10', [ratio('bump-F10', N, r, 17)], 1, True)
    line(3, 'Q of the smooth pilot at the largest s_n', [level(i, N, 17) for i in ('ramp-s18', 'curved-s18', 'square')], .6, False)
    R = ('ramp-s2.4', 'ramp-s4.8', 'ramp-s9.6', 'ramp-s18'); v = line(4, 'Q of RMG, free: n=10^5 / n=10^3, ramp', [minus(level(i, N, 6), level(i, 1000, 6)) for i in R], 1, True); by_median(4, [median(i, N, 6) - median(i, 1000, 6) for i in R], 1, True, v)
    for f in ('updown', 'wave'): line(5, f'Q of the string: 16 turns / 2 turns, {f}', [minus(level(f + '-t16', N, 12), level(f + '-t2', N, 12))], 1, True)
    narrow = (('ripple-w1', 'ripple-w1.8'), ('train-w1', 'train-w1.4', 'train-w2'))
    for f in narrow: line(6, f'average of trees / smooth pilot, {f[0][:-3]}', [ratio(i, N, 18, 17) for i in f], 1, False)
    J = q('jumps', 'on a line'); line(7, 'average of trees / smooth pilot, lines with jumps', [ratio(i, N, 18, 17) for i in J], 1, False)
    for r in (17, 18): v = line(7, f'RMG, free / rule {r}, lines with jumps, n=10^3', [ratio(i, 1000, 6, r) for i in J], 1, False); by_median(7, [median(i, 1000, 6) - median(i, 1000, r) for i in J], 1, False, v)
    line(8, 'CART stopped / pruned, r<=0.1, n=10^4', [ratio(i, 10**4, 15, 14) for i in ('first-cut-bump-r0.05', 'first-cut-bump-r0.1', 'first-cut-ripple-r0.06', 'first-cut-ripple-r0.1')], 1.3, True)
    line(9, 'Q of rule 10: flat pieces / tilted', [minus(level(f'flat-rise-q{a}', N, 10), level(f'flat-tilted-q{a}', N, 10)) for a in ('0.5', '0.75', '0.9')], 1, True)
    st = [k for k in bench.read('catalogue.json') if k.startswith('trap-stairs-n5-')]; worst = lambda r: max((level(i, N, r, 1.) for i in st), key=lambda z: z[0]); line(10, 'taut string / smooth pilot, worst of five stairs', [minus(worst(12), worst(17))], 1, False)
    for r in range(1, 6): i = min((f'pole-end-{b}' for b in ('0.25', '0.3', '0.35', '0.4', '0.45')), key=lambda i: level(i, N, r)[0]); line(11, f'least Q of rule {r}, beta>=1/4, at {i}', [level(i, N, r)], 2, True)
    for r in range(1, 6):
        for d in 'HR': a, b, c = (level(f'tails-{d}-{k}', N, r) for k in ('exponential', 'a1', 'a0.25')); line(12, f'Q of rule {r}: tail a=1 / exponential, {d}', [minus(b, a)], 1, True); print(f'          beside it: a=0.25 / a=1 {math.exp(c[0] - b[0]):.3g}, and loss over the integral of f^2 at the three: ' + ' '.join(f'{math.exp(level(i, N, r, 1.)[0]) / bench.numbers(i)["f2"]:.3g}' for i in (f'tails-{d}-{k}' for k in ('exponential', 'a1', 'a0.25'))))
    o = [r for r in range(1, 19)]; line(13, 'forest / best single rule, smooth', [best(i, N, 20, o) for i in ('ramp-s18', 'curved-s18')], 1, False); line(13, 'forest / best single rule, narrow ripples', [best(i, N, 20, o) for f in narrow for i in f], 1, True)


if __name__ == '__main__': read(); main()
