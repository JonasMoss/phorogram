"""Tags for kernels and splines, for the densities of all versions. By an AI agent. No human has read this.

    python3 tags2.py            writes tags.tsv
    python3 tags2.py check      compares with closed forms and with plain quadrature

f2       int f^2, to about 15 digits
J2 J4    J_s = int f^(2s/(2s+1)) |f^(s)|^(2/(2s+1)) away from the rough points. inf: a pole of order 1/(2s+2) or more. Empty: endlessly many corners
F2 F4    F_s = (int |f^(s)|^2)^(1/(2s+1)) / J_s. What one bandwidth costs over the best local ones. inf: f is not in H^s on its domain
sobolev  f is in H^s on its domain exactly for s < sobolev
beta     the order of the strongest pole, and 0 without a pole like a power
logpole  the power gamma of the strongest logarithmic pole
left right   f, f' and f'' at a finite end
"""
import json, multiprocessing, os, sys
import numpy as np
from lib2 import *
import bench, classes
EPS = 2.**-52; U, W = np.polynomial.legendre.leggauss(12); BACK = np.linalg.inv(np.polynomial.legendre.legvander(U, 11)); FINE = np.linspace(-1, 1, 33)
OUT = ['id', 'version', 'f2', 'J2', 'J4', 'F2', 'F4', 'sobolev', 'beta', 'logpole', 'left', 'right']


def D(s, at=U):
    "takes values at the nodes to the derivative of order s of the polynomial through them"
    C = BACK
    for _ in range(s): C = np.polynomial.legendre.legder(C, axis=0)
    return np.polynomial.legendre.legvander(np.atleast_1d(at), 11 - s) @ C


def cells(m):
    """origins and edges of cells on which f is a polynomial up to rounding, or that are tiny. Near a rough point they halve 200 times"""
    P = sorted(x for x in classes.singular(m) if m.lo <= x <= m.hi and abs(x) < INF); mid = float(m.ppf(.5) if hasattr(m, 'ppf') else m.quantiles(np.array([.5]))[0]); ends = [x for x in (m.lo, m.hi) if abs(x) < INF]; P = np.unique(P + ends + ([mid] if m.domain != 'I' else [])); P = P[np.r_[True, np.diff(P) > 1e-13 * np.maximum(1, np.abs(P[1:]))]]
    O, A, B = [], [], []; halves = 2.**-np.arange(0, 201); add = lambda o, e, sd: (O.extend([o] * (len(e) - 1)), A.extend(sd * e[1:]), B.extend(sd * e[:-1]))
    def side(x, L, sd): add(x, L * (halves if any(e != int(e) for e in m.beside(x, sd)[2]) else np.array([1., 0.])), sd)
    for a, b in zip(P[:-1], P[1:]): L = (b - a) / 2; side(a, L, 1); side(b, L, -1)
    w = 1 / Table(m).I(Table(m).f**2); far = w * 2.**np.arange(200, -201, -1.) if any(isinstance(b.tail, tuple) for b in m.base) else w * 2.**np.arange(60, -201, -1.)
    if m.hi == INF: add(P[-1], far[far > w], 1); side(P[-1], far[far > w][-1], 1)
    if m.lo == -INF: add(P[0], far[far > w], -1); side(P[0], far[far > w][-1], -1)
    S = max(abs(l) for w_, b_, l, g in m.parts()); o, a, b = (np.array(v, float) for v in (O, A, B)); a, b = np.minimum(a, b), np.maximum(a, b); done = []
    for depth in range(46):
        f = units.value(m, o[:, None], (a + b)[:, None] / 2 + (b - a)[:, None] / 2 * U); c = np.abs(f @ BACK.T); tol = np.maximum(1e-10, 40 * EPS * np.maximum(np.abs(o), S) / np.maximum(np.maximum(np.abs(a), np.abs(b)), 1e-300)); bad = (c[:, -3:].max(1) > tol * c.max(1)) & (c.max(1) * (b - a) > 1e-40) & (depth < 45); done.append((o[~bad], a[~bad], b[~bad], f[~bad]))
        o, a, b = o[bad], a[bad], b[bad]
        if len(o) > 20000: raise ValueError('the cells do not get better')
        if not len(o): break
        c = (a + b) / 2; o, a, b = np.r_[o, o], np.r_[a, c], np.r_[c, b]
    return tuple(np.concatenate(z) for z in zip(*done))


def tags2(m):
    t = Table(m); o, a, b, f = cells(m); h = (b - a)[:, None] / 2; w = h * W; r = dict(f2=float(t.I(t.f**2))); sob = classes.order(m); beta = max([-e for w_, b_, l, g in m.parts() for x, sd, e in [p[:3] for p in b_.pts] if e < -1e-200], default=0.)
    top = np.abs(f).max(1); zig = any(q.zigzag for q in m.base)
    for s in (2, 4):
        M = D(s); g = np.abs(f @ M.T) / h**s; g[g < 30 * EPS * np.abs(M).sum(1).max() * top[:, None] / h**s] = 0; cost = (w * np.maximum(f, 0)**(2 * s / (2 * s + 1)) * g**(2 / (2 * s + 1))).sum(1)
        sign = f @ D(s, FINE).T; sign[np.abs(sign) < 30 * EPS * np.abs(M).sum(1).max() * top[:, None]] = 0; turn = sign[:, 1:] * sign[:, :-1] < 0
        for i in np.where(turn.any(1))[0]:          # |f^(s)|^(2/(2s+1)) has a cusp where f^(s) is 0
            p = np.polynomial.legendre.Legendre(BACK @ f[i]); q = p.deriv(s); E = np.r_[-1., [brentq(q, FINE[k], FINE[k + 1], xtol=1e-15) for k in np.where(turn[i])[0]], 1.]; L = np.diff(E)[:, None] / 2; z = (1 + U) / 2; y = np.c_[E[:-1, None] + L * z**9, E[1:, None] - L * z[::-1]**9]; v = L * np.r_[9 * z**8 * W / 2, (9 * z**8 * W / 2)[::-1]]
            cost[i] = h[i, 0] * (v * np.maximum(p(y), 0)**(2 * s / (2 * s + 1)) * np.abs(q(y) / h[i, 0]**s)**(2 / (2 * s + 1))).sum()
        j = cost.sum()
        J = None if zig else INF if beta * (2 * s + 2) >= 1 - 1e-12 else float(j)
        if J is not None and 0 < beta and J < INF:                  # what is left of the 200 halvings at a pole of order beta: a geometric series. Exact for the strongest pole
            q = 2.**-((1 - beta * (2 * s + 2)) / (2 * s + 1)); near = np.abs(a) + np.abs(b) < 1e-45; last = {}
            for O, e, v in zip(o[near], np.maximum(np.abs(a), np.abs(b))[near] * np.where(a[near] >= 0, 1, -1), cost[near]):
                k = (O, e > 0)
                if k not in last or abs(e) < last[k][0]: last[k] = (abs(e), v)
            J += sum(v * q / (1 - q) for _, v in last.values())
        r[f'J{s}'] = J; r[f'F{s}'] = None if J is None else INF if sob <= s or J == INF else None if J == 0 else float((w * g * g).sum()**(1 / (2 * s + 1)) / J)
    r['sobolev'] = sob; r['beta'] = beta; r['logpole'] = max([p[2]['g'] for p in m.spec if p[1] == 'logpole'], default=0.)
    for name, x, sd in (('left', m.lo, 1), ('right', m.hi, -1)):
        if abs(x) == INF: r[name] = None; continue
        v, k, E = m.beside(x, sd); E = [e for e in E if e != int(e)]; i = np.where(np.abs(o + (a if sd > 0 else b) - x) <= 0)[0]; i = i[np.argmax((b - a)[i])] if len(i) else None; out = []
        here = np.where((o == x) & (sd * (a + b) > 0))[0]; far = np.maximum(np.abs(a), np.abs(b))[here]; near = here[np.argmin(np.abs(np.log(far / (1e-5 if len(here) > 100 else far.min()))))]; u = -1. if sd > 0 else 1.
        for s in (0, 1, 2): z = float((D(s, u) @ f[near])[0] / h[near, 0]**s); out.append('inf' if any(e < s for e in E) else float(v) if s == 0 else float('%.6g' % k) if s == 1 and E else 0. if abs(z) < 1e3 * EPS * np.abs(D(s, u)).sum() * top[near] / h[near, 0]**s else float('%.6g' % z))
        r[name] = out
    return r


def one(a):
    i, v, j = a
    try: return dict(id=i, version=v, **tags2(Density(j['domain'], *j['parts'])))
    except Exception as e: return dict(id=i, version=v, error=repr(e))


def check():
    from scipy.stats import norm
    def near(name, x, y, tol): ok = abs(x / y - 1) <= tol; print('ok   ' if ok else 'FAILS', f'{name:60}{x:.10g} {y:.10g}'); return ok
    y = (np.arange(200000) + .5) / 2e5; r = tags2(Density('I', [1., 'wave', dict(k=1, a=.5)])); ok = []
    for s in (2, 4): g = .5 * (2 * np.pi)**s * np.abs(np.cos(2 * np.pi * y)); J = np.mean((1 - .5 * np.cos(2 * np.pi * y))**(2 * s / (2 * s + 1)) * g**(2 / (2 * s + 1))); ok += [near(f'J{s} of a wave', r[f'J{s}'], J, 1e-3), near(f'F{s} of a wave', r[f'F{s}'], np.mean(g**2)**(1 / (2 * s + 1)) / J, 1e-3)]
    z = (np.arange(400000) + .5) / 2e4 - 10; f = norm.pdf(z); H = {2: z**2 - 1, 4: z**4 - 6 * z**2 + 3}
    for s in (2, 4): r = tags2(Density('R', [1., 'normal', {}, 3., 2.])); ok.append(near(f'J{s} of a normal density', r[f'J{s}'], (f**(2 * s / (2 * s + 1)) * np.abs(H[s] * f)**(2 / (2 * s + 1))).sum() / 2e4 / 2, 1e-3))
    for b in (.02, .05, .08, .1, .15):          # x^-b (1-b): f^(s) = (1-b) b(b+1)...(b+s-1) x^(-b-s)
        r = tags2(Density('I', [1., 'purepole', dict(b=b)]))
        for s in (2, 4): J = (1 - b)**((2 * s + 2) / (2 * s + 1)) * np.prod([b + i for i in range(s)])**(2 / (2 * s + 1)) / (1 - (b * (2 * s + 2) + 2 * s) / (2 * s + 1)) if b * (2 * s + 2) < 1 else INF; ok.append(near(f'J{s} of a pole of order {b}', r[f'J{s}'], J, 1e-4) if J < INF else r[f'J{s}'] == INF)
    r = tags2(Density('I', [1., 'beta', dict(a=2.5, b=3.)])); print(r); ok.append(r['sobolev'] == 2. and r['left'][1] == 0 and r['left'][2] == 'inf')
    print('all checks passed' if all(ok) else 'FAILED'); return all(ok)


if __name__ == '__main__':
    if sys.argv[1:] == ['check']: sys.exit(not check())
    cat = [(i, 1, d) for i, d in bench.read('catalogue.json').items() if not d['special']]
    with open(os.path.join(HERE, 'catalogue.json')) as f: cat += [(i, 2, d) for i, d in json.load(f).items()]
    with multiprocessing.Pool(int(os.environ.get('JOBS', 2))) as pool: R = pool.map(one, cat, chunksize=4)
    for r in R:
        if 'error' in r: print('FAILED', r)
    g = lambda v: '' if v is None else json.dumps(v) if isinstance(v, list) else str(v) if isinstance(v, (int, str)) else '%.16g' % v
    with open(os.path.join(HERE, 'tags.tsv'), 'w') as f: f.write('\t'.join(OUT) + '\n' + ''.join('\t'.join(g(r.get(k)) for k in OUT) + '\n' for r in R))
    print(len(R), 'densities')
