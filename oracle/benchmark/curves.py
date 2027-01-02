"""Exact mean losses of partitions fixed before the data, for n = 10^2, 10^2.5, ..., 10^6.

A bin with probability p and width h has mean loss  (integral of f^2 over it) + p/(nh) - (1+1/n) p^2/h."""
import heapq
import numpy as np
from parts import INF
from tags import Table, tags

NS = 10.**np.arange(2, 6.01, .5)
LIMIT = .8254818          # (3/2) 6^(-1/3)


def grid(m, t, M):
    "edges: 60 percent even in the integral of theta, 25 percent even in probability, the rest geometric around special points"
    sp = np.array(m.special()); out = [sp, t.x[:0]]
    for y, k in ((t.w * t.theta, .6), (t.w * t.f, .25)):
        y = np.where(np.isfinite(y), y, 0); T = np.cumsum(y)
        if T[-1] > 0: out.append(np.interp(np.linspace(0, 1, int(k * M) + 1), T / T[-1], t.x))
    R = [x for x in sp if x not in (m.lo, m.hi)] + [x for x in sp if x in (m.lo, m.hi)]
    if 0 < len(R) < 200:
        g = np.geomspace(1e-13, 1, max(6, int(.15 * M / len(R) / 2)))
        for x in R: out += [x + g, x - g]
    if m.domain == 'I': out.append(np.linspace(0, 1, 129))
    x = np.unique(np.concatenate(out)); x = x[np.isfinite(x) & (x >= m.lo) & (x <= m.hi) & (np.abs(x) < 1e290)]
    return x[np.r_[True, np.diff(x) > 4e-16 * np.maximum(np.abs(x[1:]), 1e-280)]]


def best_partition(m, x, n, f2):
    "V_n by dynamic programming over all pairs of edges. On [0,inf) and R the outer bins may be left out (H = 0)"
    F = m.cdf(x); D = np.empty(len(x)); D[0] = 0.; a, b = 1 + 1 / n, 1 / n; left = m.lo == -INF
    for j in range(1, len(x)):
        p = F[j] - F[:j]; v = (D[:j] + p * (b - a * p) / (x[j] - x[:j])).min(); D[j] = min(v, 0.) if left else v
    v = f2 + (D.min() if m.hi == INF else D[-1]); return v if v > 1e-11 * f2 else 0.


def V(m, t, tg):
    out = []; have = {}
    for n in NS:
        M = int(np.clip(12 * min(tg['Theta'], 1e4) * n**(1 / 3), 3000, 24000)); M = 3000 * 2**int(np.ceil(np.log2(M / 3000)))
        if M not in have: have[M] = grid(m, t, M)
        out.append(best_partition(m, have[M], n, tg['f2']))
    return np.array(out)


def equal_unit(m, f2, K=3000):
    "on [0,1]: E_n, the least over k of the mean over k..1.2k, and the least over single k"
    S = []; ks = []; rng = np.random.default_rng(0)
    def add(k): p = np.diff(m.cdf(np.arange(k + 1) / k)); ks.append(k); S.append(float(p @ p) * k)
    def least():
        k, s = np.array(ks), np.array(S); hi = np.searchsorted(k, 1.2 * k, side='right'); ok = 1.2 * k <= k[-1]; L = f2 + k / NS[:, None] - (1 + 1 / NS[:, None]) * s
        c = np.cumsum(np.c_[np.zeros(len(NS)), L], axis=1); return ((c[:, hi] - c[:, :-1]) / (hi - np.arange(len(k))))[:, ok].min(1), L.min(1)
    while True:             # every k up to K, then steps of about 2 percent, until the noise alone exceeds the best typical loss
        for _ in range(100 if len(ks) < K else 20): add(len(ks) + 1 if len(ks) < K else int(ks[-1] * rng.uniform(1.01, 1.03)) + 1)
        E, one = least()
        if ks[-1] / NS[-1] > 1.5 * E[-1] or ks[-1] > 3e6: return E, one


def equal_open(m, t, tg, Vn, origins=16):
    """on R: the least over widths of the mean over origins. On [0,inf): the least over h of the mean over widths in [h/1.2, h], uniform in log h, and the
    least over single widths. There a width can fit a jump or a narrow bump, so neighbouring widths differ by a third of a bin at the last such place"""
    f2 = tg['f2']; v = np.linspace(-5, 5, 161); e = np.exp(np.pi / 2 * np.sinh(v)); we = (v[1] - v[0]) * np.pi / 2 * np.cosh(v) * e
    with np.errstate(all='ignore'): y = np.minimum(np.nan_to_num(t.w * t.g**2, posinf=1e300), 1e300); up, dn = np.cumsum(y), np.cumsum(y[::-1])[::-1]
    sp = m.special(); line = m.lo == -INF; O = origins if line else 1; q = np.sort(m.quantiles(np.array([.1, .9])))
    def beyond(x, sd):
        with np.errstate(all='ignore'): L = 1 + np.abs(x)[:, None]; return float(np.nansum(L * we * m.pdf(x[:, None] + sd * L * e)**2)) / O
    def square(h):
        "the integral of (f averaged over the bins)^2, and the number of bins. Far out f is its own average"
        tol = 1e-4 * Vn[-1] * (np.pi / h)**2; i, j = np.nonzero(up > tol)[0], np.nonzero(dn > tol)[0]
        A = (t.x[i[0]] if len(i) else q[0]) if line else 0.; B = t.x[j[-1]] if len(j) else q[-1]
        if sp: A, B = min(A, sp[0]), max(B, sp[-1])
        B = max(B, A + h); i0 = np.floor(A / h) - 1 if line else 0.; i1 = np.ceil(B / h) + 1
        if i1 - i0 > 4e6: return None, 0
        k = np.arange(i0, i1 + 1); o = np.arange(O) / O; s = beyond((k[-1] + o) * h, 1) + (beyond((k[0] + o) * h, -1) if line else 0.)
        for o in range(O): p = np.diff(m.cdf((k + o / O) * h)); s += float(p @ p) / h / O
        return s, len(k)
    def loss(hs, S): return f2 + 1 / (NS[:, None] * hs) - (1 + 1 / NS[:, None]) * np.array(S)
    h = min(2 * (q[-1] - q[0]), 20 / f2); hs, S, size, typical = [], [], [], INF; step = 1.05 if line else 1.025
    while h > 0:                                                # a coarse pass, which finds the range of widths that matter
        s, k = square(h)
        if s is None: break
        hs.append(h); S.append(s); size.append(k); last = loss(np.array(hs[-1 if line else -9:]), S[-1 if line else -9:])[-1].mean(); typical = min(typical, last) if line or len(hs) >= 9 else INF
        if 1 / (NS[-1] * h) > 2 * typical: break
        h /= step
    if line: return loss(np.array(hs), S).min(1), None
    X = max([x for x in sp if np.isfinite(x)] + [q[0]]); jumps = [x for x, _ in tg['jump_list'] if x > 0]; lo, hi = hs[-1], hs[0]; fine = []; h = hi
    while h > lo:                                               # then widths whose grids differ by a third of a bin at X, where that can be paid for
        fine.append(h); k = np.interp(-h, -np.array(hs), size); h /= 1 + (min(.01, .3 * h / X) if X / h < 3000 and k < 2e4 else .02)
    fine = np.r_[fine, lo]; fit = [x / k for x in jumps for k in range(1, 1001) if lo < x / k < hi]      # widths that fit a jump count for the least loss, not for the mean
    L = loss(fine, [square(h)[0] for h in fine]); one = L.min(1) if not fit else np.minimum(L.min(1), loss(np.array(fit), [square(h)[0] for h in fit]).min(1)); z = -np.log(fine); c = np.c_[np.zeros(len(NS)), np.cumsum((L[:, 1:] + L[:, :-1]) / 2 * np.diff(z), axis=1)]
    w = np.log(1.2); ok = z + w <= z[-1]; return np.array([((np.interp(z[ok] + w, z, a) - a[ok]) / w).min() for a in c]), one


def dyadic(m, f2, depth=60):
    "D_n on [0,1]: the best partition into dyadic intervals. A cell is opened if cutting it in 8 could pay, or if it touches a special point"
    sp = np.array([x for x in m.special()]); N = NS[-1]; lev = [(np.array([0.]), np.array([0.]), np.array([1.]))]; opened = []
    for j in range(depth):
        i, a, b = lev[-1]; h = 2.**-j; F = m.cdf((i[:, None] + np.arange(1, 8) / 8) * h); F = np.c_[a, F, b]; p8 = np.diff(F, axis=1); p = b - a
        gain = (p8**2).sum(1) * 8 / h - p**2 / h; go = gain > .02 * p / (N * h)
        if j < 9: go[:] = True
        elif len(sp) < 200:
            for x in sp: go |= (i * h <= x) & (x <= (i + 1) * h) & (p**2 / h > 1e-4 * f2 / N**.5)
        opened.append(go); I = i[go]
        if not len(I): break
        mid = F[go, 4]; lev.append((np.c_[2 * I, 2 * I + 1].ravel(), np.c_[a[go], mid].ravel(), np.c_[mid, b[go]].ravel()))
    out = []
    for n in NS:
        below = None
        for j in range(len(lev) - 1, -1, -1):
            i, a, b = lev[j]; h = 2.**-j; p = b - a; c = p / (n * h) - (1 + 1 / n) * p * p / h
            if below is not None and j < len(opened): g = opened[j]; c[g] = np.minimum(c[g], below.reshape(-1, 2).sum(1))
            below = c
        out.append(f2 + float(below[0]))
    return np.array(out)


def greedy(m, x, f2):
    "G_n on [0,1]: cut the bin and the place with the largest drop in squared bias, stop at the best moment for each n"
    F = m.cdf(x); N = NS[-1]
    def cut(i, j):
        if j - i < 2: return 0., i
        k = np.arange(i + 1, j); a, b = F[k] - F[i], F[j] - F[k]; g = a * a / (x[k] - x[i]) + b * b / (x[j] - x[k]); q = int(g.argmax())
        return float(g[q] - (F[j] - F[i])**2 / (x[j] - x[i])), i + 1 + q
    n0 = len(x) - 1; g, k = cut(0, n0); heap = [(-g, 0, n0, k)]; noise, s = 1., 1.; best = f2 + 1 / NS - (1 + 1 / NS)
    while heap and -heap[0][0] > 1e-13 * f2:
        g, i, j, k = heapq.heappop(heap); s -= g; p, h = F[j] - F[i], x[j] - x[i]; a, b = F[k] - F[i], F[j] - F[k]
        noise += a / (x[k] - x[i]) + b / (x[j] - x[k]) - p / h; L = f2 + noise / NS - (1 + 1 / NS) * s; best = np.minimum(best, L)
        if L[-1] > 1.5 * best[-1]: break
        for u, v in ((i, k), (k, j)):
            g, c = cut(u, v)
            if g > 0: heapq.heappush(heap, (-g, u, v, c))
    return best


def cuts(m, x, f2):
    "share of the bias of one bin on [0,1] that the best single cut removes, and that the best two cuts remove"
    F = m.cdf(x); b0 = f2 - 1
    if b0 < 1e-12: return None, None
    with np.errstate(all='ignore'): L = np.where(x > 0, F**2 / x, 0.); g = L + np.where(x < 1, (1 - F)**2 / (1 - x), 0.); two = 0.
    for j in range(2, len(x) - 1): two = max(two, (L[1:j] + (F[j] - F[1:j])**2 / (x[j] - x[1:j])).max() + (1 - F[j])**2 / (1 - x[j]))
    return float((g.max() - 1) / b0), float((two - 1) / b0)


def onset(ratio):
    bad = np.nonzero(np.abs(ratio - 1) > .2)[0]
    return float(NS[0]) if not len(bad) else None if bad[-1] == len(NS) - 1 else float(NS[bad[-1] + 1])


def study(m, tree=True):
    "all stored numbers of a density: its tags, and the curves over NS"
    t = Table(m); g = tags(m, t); f2 = g['f2']; v = V(m, t, g); o = dict(g); o['V'] = v
    if m.domain == 'I':
        o['E'], o['Emin'] = equal_unit(m, f2); x = grid(m, t, 6000)
        if tree: o['D'], o['G'] = dyadic(m, f2), greedy(m, x, f2); o['one_cut'], o['two_cuts'] = cuts(m, x[::3] if x[-1] == x[::3][-1] else np.r_[x[::3], x[-1]], f2)
    else: o['E'], o['Emin'] = equal_open(m, t, g, v)
    for c in ('E', 'Emin', 'D', 'G'):
        if o.get(c) is not None: o[c] = np.where(o[c] > 1e-11 * f2, o[c], 0.)
    J = g['J']
    if J == 0: o['ratio'], o['onset'] = None, None
    elif J == INF: o['ratio'], o['onset'] = v / np.array([t.I(np.minimum(t.f**2, n**(-2 / 3) * t.cost)) for n in NS]), None
    else: o['ratio'] = v / (LIMIT * J * NS**(-2 / 3)); o['onset'] = onset(o['ratio']) or '>1e6'
    o['s_n'] = g['Theta'] * NS**(1 / 3) / (g['turns'] + 1)
    return o
