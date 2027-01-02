"""Classes for estimators other than histograms: the Sobolev order of each density and its shape.

    python3 classes.py          writes classes.tsv
    python3 classes.py check    compares with numbers.tsv, and with slopes of a modulus of smoothness

Every density here is smooth away from finitely many points (endless zigzags apart). If f is like |x - x0|^e there, up to a smooth function, then
f is in H^s exactly for s < e + 1/2. A jump of the k-th derivative is e = k. So one number, the order s*, says it all: f is in H^s if and only if s < s*.
"""
import csv, os, sys
import numpy as np
import bench
from tags import Table
INF, HERE = np.inf, bench.HERE
OUT = ['id', 'sobolev', 'sobolev_R', 'H2', 'shape', 'logconcave']


def own(part, b, l, g, x, outside_support):
    """the singular power e >= 2 that a part has at x by its formula, or None. Values and slopes are compared in `order`, since those of two parts can cancel"""
    k, q = part[1], part[2]; t = lambda u: abs(l + g * u - x) <= 1e-13 * max(1, abs(x)); whole = lambda e: e == int(e)
    if k == 'bend':                                  # like |t-c|^m at c, and f'' jumps at c - d and c + d
        if t(q['c']): e = q['m']; return None if whole(e) and (e % 2 == 0) == (q['shape'] != 'inflection') else e
        return 2. if t(q['c'] - q['d']) or t(q['c'] + q['d']) else None
    if k == 'ripple': return 3. if t(q['c'] - q['r']) or t(q['c'] + q['r']) else None
    if k == 'subbotin': return q['a'] if t(0.) and not (whole(q['a']) and q['a'] % 2 == 0) else None
    e = next((p[2] for p in b.pts if t(p[0])), None)
    if k in ('beta', 'gamma', 'weibull', 'loglogistic', 'power', 'cusp') and e is not None and (not whole(e) or outside_support): return e
    return None


def singular(m):
    "the special points, and those that the parts do not list since only the second or third derivative jumps there"
    P = set(m.special())
    for (w, b, l, g), part in zip(m.parts(), m.spec):
        q = part[2]; P |= {float(l + g * u) for u in ([q['c'] - q['d'], q['c'], q['c'] + q['d']] if part[1] == 'bend' else [q['c'] - q['r'], q['c'] + q['r']] if part[1] == 'ripple' else [])}
    return P


def order(m, outside=False):
    """s*. With `outside` the density is taken on the whole line, zero outside its domain"""
    s = [INF]; parts = list(zip(m.parts(), m.spec))
    for w, b, l, g in m.parts():
        if b.zigzag:                                # widths k^-(q+1), swings k^-r: the squared H^s norm is sum k^(-2r + (q+1)(2s-1))
            q, r = b.zigzag[:2]; s.append(min(1.5, .5 + (2 * r - 1) / (2 * (q + 1))))
    for x in sorted(singular(m)):
        inside = not x in (m.lo, m.hi); both = inside or outside
        L = {sd: m.beside(x, sd) if inside or (x == m.lo) == (sd > 0) else (0., 0., []) for sd in (-1, 1)}
        if not both: L = {1 if x == m.lo else -1: L[1 if x == m.lo else -1]}
        E = [e for v, k, E in L.values() for e in E]; s += [e + .5 for e in E if e != int(e)]
        for (w, b, l, g), part in parts:
            e = own(part, b, l, g, x, both)
            if e is not None and (e >= 2 or e != int(e)): s.append(e + .5)
        if not both or min(E, default=0) < 0: continue
        (v0, k0, _), (v1, k1, _) = L[-1], L[1]; K = sum(w / g**2 for w, b, l, g in m.parts())
        if abs(v0 - v1) > 1e-9 * max(v0, v1): s.append(.5)
        elif all(e >= 1 for e in E) and abs(k0 - k1) > 1e-9 * max(abs(k0), abs(k1)) + 1e-12 * K: s.append(1.5)
        C = [(w / abs(g)**3, abs(g), sd) for (w, b, l, g), part in parts if part[1] == 'bump' for sd in (-1, 1) if abs(l + sd * abs(g) - x) <= 1e-13 * max(1, abs(x))]       # bumps that end here, with their curvatures
        c = [sum(sd * z for z, g, sd in C), sum(sd * z / g**2 for z, g, sd in C)]
        if C: s.append(2.5 if abs(c[0]) > 1e-9 * max(z for z, g, sd in C) else 4.5 if abs(c[1]) > 1e-9 * max(z / g**2 for z, g, sd in C) else INF)
    return float(min(s))


def shape(m, r):
    """uniform, monotone, unimodal or the number of modes, on the declared domain. And whether log f is concave there"""
    t = Table(m); ok = (t.f > 0) & (np.abs(t.x) < 1e50); f, x = t.f[ok], t.x[ok]; d = np.diff(f); a = np.sign(np.where(np.abs(d) > 1e-11 * np.maximum(f[1:], f[:-1]), d, 0)); a = a[a != 0]; a = a[np.r_[True, a[1:] != a[:-1]]] if len(a) else a
    zig = any(b.zigzag for b in m.base)
    modes = INF if zig else int((a == -1).sum() + (len(a) > 0 and a[-1] == 1)); name = 'uniform' if not len(a) else 'monotone' if len(a) == 1 and not zig else 'unimodal' if list(a) == [1, -1] else f'{modes:g} modes'
    ends = (min(l + min(g * b.lo, g * b.hi) for w, b, l, g in m.parts()), max(l + max(g * b.lo, g * b.hi) for w, b, l, g in m.parts()))
    if any(j[0] not in ends for j in r['jump_list'] or []) or r['beta'] or zig or name.endswith('modes'): return name, False          # a jump to zero at the end of the support is allowed
    with np.errstate(all='ignore'): y, g = m.at(x[f > 1e-200 * f.max()], 0.); g = g / y             # further out the digits are gone
    g = g[np.isfinite(g)]; return name, bool((np.diff(g) <= 1e-7 * (1 + np.abs(g[1:]))).all())


def rows():
    for id in bench.read('catalogue.json'):
        m, r = bench.density(id), bench.numbers(id); a, b = order(m), order(m, True); n, c = shape(m, r)
        yield dict(id=id, sobolev=a, sobolev_R=b, H2=a > 2, shape=n, logconcave=c)


def modulus(m, h):
    """L2 norm of the fourth differences of f with step h on [0,1]. It is like h^min(s*, 4). Between the places p - ih where one of the five values meets
    a special point p, the nodes crowd towards both ends, and the offset from p is kept apart, so that poles lose no digits"""
    P = np.array(sorted({0., 1.} | singular(m))); H = h * np.arange(0, round(1 / h) - 3); A = np.r_[(P[:, None] - h * np.arange(5)).ravel(), H]; B, n = np.unique(A, return_index=True)
    c = np.r_[np.repeat(P, 5), H * np.nan][n]; i = np.r_[np.tile(np.arange(5), len(P)), H * 0][n]; ok = (B >= 0) & (B <= 1 - 4 * h); B, c, i = B[ok], c[ok], i[ok]
    u = np.linspace(-4.2, 4.2, 33); e = 1 / (1 + np.exp(np.pi * np.sinh(np.abs(u)))); w = (u[1] - u[0]) * np.pi * np.cosh(u) * e * (1 - e); total = 0.; L = np.diff(B)
    for left, k in ((True, slice(0, -1)), (False, slice(1, None))):
        q = (u < 0) if left else (u >= 0); d = (L[:, None] * e[q]) * (1 if left else -1); f = 0.
        for j, z in enumerate((1, -4, 6, -4, 1)):
            base = np.where(np.isnan(c[k]), B[k] + j * h, np.where(i[k] == j, c[k], B[k] + j * h)); f = f + z * m.at(np.repeat(base[:, None], d.shape[1], 1).ravel(), d.ravel())[0].reshape(d.shape)
        total += (f**2 * w[q] * L[:, None]).sum()
    return np.sqrt(total)


if __name__ == '__main__':
    if sys.argv[1:] != ['check']:
        with open(os.path.join(HERE, 'classes.tsv'), 'w') as f:
            w = csv.DictWriter(f, OUT, delimiter='\t', lineterminator='\n'); w.writeheader(); w.writerows({k: f'{v:.7g}' if isinstance(v, float) else v for k, v in r.items()} for r in rows())
    bad = 0
    for r in csv.DictReader(open(os.path.join(HERE, 'classes.tsv')), delimiter='\t'):
        t, s = bench.numbers(r['id']), float(r['sobolev'])
        if (s > 1) != t['H1'] or (s >= 1.5) != t['S'] or abs(t['beta'] - max(.5 - s, 0)) > 1e-6 or float(r['sobolev_R']) > s: bad += 1; print('differs from numbers.tsv:', r, t['H1'], t['S'], t['beta'], t['pstar'])
    print('order against H1, (S) and the poles:', 'ok' if not bad else f'{bad} differ'); seen = set()
    for r in csv.DictReader(open(os.path.join(HERE, 'classes.tsv')), delimiter='\t'):          # one density on [0,1] for each kind of rough part and each order
        m, s = bench.density(r['id']), float(r['sobolev']); key = (r['sobolev'], m.spec[0][1])
        if m.domain != 'I' or key in seen or s > 4 or len(m.spec) > 4 or any(b.zigzag for b in m.base): continue
        seen.add(key); y = [modulus(m, 2.**-j) for j in (6, 7, 9, 10, 12, 13)]; v = [np.log2(y[j] / y[j + 1]) for j in (0, 2, 4)]; print(f"{r['id']:28s} {m.spec[0][1]:8s} s* = {s:<5g} slopes", *(f'{q:.2f}' for q in v), '' if abs(v[-1] - s) < .1 else '  <-- far')
