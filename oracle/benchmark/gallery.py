"""python3 gallery.py      writes gallery.html, a picture of each density with its main numbers. Reads the files that build.py wrote"""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from bench import curve, density, numbers, read
from parts import INF

PROBLEMS = [('natural', 'Shapes like those of real data', 'nothing in order: most are made up with one kind of data in mind, the others are drawn at random'),
            ('onset', 'How many natural lengths does a monotone piece need before the limit is near?', 'natural lengths per monotone piece at n = 1000'), ('equal-vs-free', 'What does it cost that all bins have the same width?', 'F, the price of equal widths in the limit'),
            ('equal-choice', 'How well do cross-validation and AIC choose the number of equal bins?', 'u for cross-validation, or ρ for AIC'), ('turns', 'What does each change of direction cost?', 'number of turns'),
            ('waves', 'What if many clear modes are in step with the grid of a rule, or just out of step?', 'number of modes'), ('modes', 'What do clear modes cost, when they are far apart or of very different size?', 'number of modes, or the share of the floor'),
            ('hidden', 'What if a smooth pilot misses a ripple that a good histogram would see?', 'width of a bend, in natural lengths'), ('flat', 'What does a rule pay where the density has no slope?', 'probability of the flat pieces'),
            ('stationary', 'Does one point with slope zero matter?', 'order of the point'), ('first-cut', 'What if the first cut shows almost nothing, but two cuts show nearly everything?', 'place, or share of the gain'),
            ('few-cuts', 'What if two partitions into few bins are nearly equally good?', 'distance from a tie'), ('poles', 'What do poles cost each kind of bins?', 'order, number, or distance of the poles'), ('roughness', 'What do free bins and equal bins notice of the roughness, at equal difficulty?', 'p*'),
            ('jumps', 'Does the number of jumps matter, or only their size?', 'number of jumps, or height in units of the noise'), ('place', 'How much does the place of one rough point matter?', 'the place'), ('tails', 'How does the number of bins depend on the tail, when the loss does not?', 'the tail'),
            ('domain', 'What does it cost not to know where the density ends?', 'height at the end'), ('unbounded', 'Do six of the answers hold on the half-line and the line?', 'as in the other problem'), ('trap', 'How much does any rule lose where the sample cannot show what the best cuts depend on?', 'the sample size and the member'),
            ('composite', 'What happens when several features come together?', 'six things at once, see the card')]


def thin(x, y, tol=.0015):
    "the corners of a line that stays within tol of the given one. x and y run over [0,1]"
    keep = np.zeros(len(x), bool); keep[[0, -1]] = True; todo = [(0, len(x) - 1)]
    while todo:
        a, b = todo.pop()
        if b - a < 2: continue
        u = (x[a + 1:b] - x[a]) / max(x[b] - x[a], 1e-12); d = np.abs(y[a + 1:b] - y[a] - u * (y[b] - y[a])); k = int(d.argmax())
        if d[k] > tol: keep[a + 1 + k] = True; todo += [(a, a + 1 + k), (a + 1 + k, b)]
    return keep


def picture(id):
    "a polyline in a box of 1000 by 400, the part of the axis that it shows, and the height where it is cut off"
    m = density(id); lo = 0. if m.lo == 0 else None; hi = 1. if m.hi == 1 else None
    if lo is None or hi is None:
        s = np.sort(m.quantiles(np.linspace(.001, .999, 999))); F = m.cdf(s); a, b, c, e = s[np.searchsorted(F, [.02, .95 if lo == 0 else .98, .25, .6]).clip(0, len(s) - 1)]
        reach = 12 * max(e - c, 1e-9); a, b = max(a, c - reach), min(b, e + reach)
        pad = .08 * (b - a); lo = a - pad if lo is None else lo; hi = b + pad if hi is None else hi
    sp = np.array([x for x in m.special() if lo <= x <= hi][:400]); e = 1e-9 * (hi - lo); near = (sp[:, None] + np.r_[-np.geomspace(1e-9, .05, 25), np.geomspace(1e-9, .05, 25)] * (hi - lo)).ravel() if len(sp) < 40 else np.r_[sp - e, sp + e]
    x = np.unique(np.clip(np.r_[np.linspace(lo, hi, 1201), near, m.quantiles(np.linspace(.01, .99, 99))], lo + e, hi - e)); y = m.pdf(x); mean = (m.cdf(np.array([hi]))[0] - m.cdf(np.array([lo]))[0]) / (hi - lo); top = y.max(); cut = min(top, max(6 * mean, 1.3 * np.quantile(y[np.searchsorted(x, np.linspace(lo, hi, 400), side='right').clip(0, len(x) - 1)], .9)))
    if top < 5 * cut and numbers(id)['beta'] == 0: cut = top
    u, v = (x - lo) / (hi - lo), np.minimum(y, cut) / (1.04 * cut); k = thin(u, v); p = np.c_[np.round(1000 * u[k]), np.round(400 * (1 - v[k]))].astype(int)
    return p.ravel().tolist(), [float('%.3g' % lo), float('%.3g' % hi)], [float('%.3g' % cut), 'inf' if numbers(id)['beta'] > 0 else float('%.3g' % top) if top > 1.001 * cut else 0]


def main():
    cat = read('catalogue.json'); D = {}; num = lambda v: None if v is None else '∞' if v == INF else float('%.3g' % v) if isinstance(v, float) else v
    for id, d in cat.items():
        t = numbers(id); pic, axis, top = picture(id); V = curve(id, 'V'); r = {}
        for c in ('E', 'Emin', 'D', 'G'):
            y = curve(id, c)
            if y is not None and (V > 0).all() and (y > 0).all(): r[c] = [float('%.3g' % z) for z in y / V]
        onset = t['onset']
        D[id] = dict(d=d['domain'], p=pic, x=axis, t=top, why=d['why'], r=r, V=[float('%.3g' % z) for z in V], l=None if curve(id, 'ratio') is None else [float('%.3g' % z) for z in curve(id, 'ratio')],
                     n=dict(J=num(t['J']), Theta=num(t['Theta']), F=num(t['F']), q=num(t['flat']), turns=num(t['turns']), p=num(t['pstar']), jumps=num(t['jumps']), u=num(t['u']), rho=num(t['rho']), B=num(t['B']), onset=num(onset), tail=' '.join(map(str, t['tail'])) if isinstance(t['tail'], list) else num(t['tail'])))
    M = {p: [[r['id'], r['series'].replace('unbounded: ', ''), r['value'], r['role'], r['breaks']] for r in read('members.tsv') if r['problem'] == p] for p, *_ in PROBLEMS}
    with open(os.path.join(HERE, 'gallery.template.html')) as f: s = f.read()
    with open(os.path.join(HERE, 'gallery.html'), 'w') as f: f.write(s.replace('/*DATA*/', f"const P={json.dumps(PROBLEMS, ensure_ascii=False)},\nM={json.dumps(M, ensure_ascii=False, separators=(',', ':'))},\nD={{\n" + ',\n'.join(f'{json.dumps(i)}:{json.dumps(d, ensure_ascii=False, separators=(",", ":"))}' for i, d in D.items()) + '\n};'))
    print(len(D), 'densities')


if __name__ == '__main__': main()
