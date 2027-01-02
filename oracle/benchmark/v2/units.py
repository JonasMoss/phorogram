"""Units for estimators with f known, on [0,1], [0,inf) and R, for n = 10^2, 10^2.5, ..., 10^6. By an AI agent. No human has read this.

    V    least mean loss of bins fixed before the data (that of version 1)
    P1, P3    the same for separate pieces of degree 1 and 3
    U1, U3    the same for splines of degree 1 and 3, where each knot is smooth or a full cut. The knots are searched, so this is the exact loss of some spline
    E1, E3    splines on equal knots, all smooth: the least over h of the mean over widths in [h/1.2, h], with a random origin on R
    K, Kopen  Gaussian kernel, one bandwidth, with reflection at the ends of the domain, and without

The projection of the sample on the span of orthonormal p_j has the mean loss int f^2 - sum t_j^2 + (sum int p_j^2 f - sum t_j^2)/n with t_j = int p_j f. Everything but K rests on this.
Outside all pieces the estimate is 0. So outer pieces may be left out on [0,inf) and R, and the error there is in int f^2."""
import os, sys
import numpy as np
from math import comb
from numpy.polynomial import Polynomial, legendre
from scipy.fft import dct
from scipy.interpolate import BSpline
from scipy.linalg import solve_triangular, solveh_banded
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, '..')]
from parts import INF
from curves import NS, V as bins, grid
from tags import Table, rough
X8, W8 = legendre.leggauss(8); X8, W8 = (X8 + 1) / 2, W8 / 2
PHI = [np.sqrt(2 * j + 1) * Polynomial(legendre.leg2poly([0] * j + [1]))(Polynomial([-1, 2])).coef for j in range(4)]; SQ = [np.convolve(p, p) for p in PHI]


# ---------------------------------------------------------------- moments and separate pieces
def clean(x): x = np.unique(x); x = x[(np.abs(x) < 1e40) & ((x == 0) | (np.abs(x) > 1e-40))]; return x[np.r_[True, np.diff(x) > 1e-15 * np.maximum(np.abs(x[1:]), 1e-25)]]


def mesh(m, t, M):
    "the edges of version 1, and quantiles of each part, so that narrow parts get their share"
    q = np.linspace(0, 1, max(8, 400 // len(m.base)) + 1)[1:-1]; return clean(np.r_[grid(m, t, M), m.quantiles(q)])


class Cells:
    "f on fine cells: nodes X (one row per cell), weights times f, and moments about the left edge of each cell"
    def __init__(s, m, x):
        s.x = x; a, b = x[:-1], x[1:]; w = b - a; sp = np.array(m.special()); near = lambda y: np.abs(sp[np.clip(np.searchsorted(sp, y), 0, len(sp) - 1)] - y) <= 4e-16 * np.abs(y) if len(sp) else y != y
        L = near(a) | near(np.nextafter(a, -INF)); R = (near(b) | near(np.nextafter(b, -INF))) & ~L; q = 12; W = np.tile(W8, (len(a), 1)); W[L | R] = q * X8**(q - 1) * W8
        U = np.tile(X8, (len(a), 1)); U[L] = X8**q; s.X = a[:, None] + w[:, None] * U; s.X[R] = b[R][:, None] - w[R][:, None] * X8**q; U[R] = 1 - X8**q
        f = m.pdf(s.X.ravel()).reshape(U.shape); f = np.where(np.isfinite(f), f, 0); S = (f * W).sum(1) * w; p = np.diff(m.cdf(x)); fix = np.where(S > 0, p / np.where(S > 0, S, 1), 1)
        bad = (np.abs(fix - 1) > .2) & (p > 1e-13)
        if bad.any(): raise ValueError(f'the nodes miss mass in {bad.sum()} cells, the first at {a[bad][0]}')
        s.fw = f * W * w[:, None] * np.where(np.abs(fix - 1) < .2, fix, 1)[:, None]; s.mom = np.array([(s.fw * (w[:, None] * U)**k).sum(1) for k in range(7)])


def costs(c, idx, d, span=None):
    "for pieces between the edges idx[i] < idx[i+1+j]: sum t^2, and sum int p^2 f. Lists of arrays, one per left edge"
    T, Z = [], []; x = c.x
    for i, a in enumerate(idx[:-1]):
        J = idx[i + 1:] if span is None else idx[i + 1:i + 1 + span]; D = x[a:J[-1]] - x[a]; w = x[J] - x[a]; pw = [np.ones(len(D))]
        for _ in range(2 * d): pw.append(pw[-1] * D)
        mu = np.array([np.cumsum(sum(comb(k, j) * pw[k - j] * c.mom[j, a:J[-1]] for j in range(k + 1)))[J - a - 1] / w**k for k in range(2 * d + 1)])
        T.append(sum((PHI[j] @ mu[:j + 1])**2 for j in range(d + 1)) / w); Z.append(sum(SQ[j] @ mu[:2 * j + 1] for j in range(d + 1)) / w)
    return T, Z


def path(T, Z, price, free, shrink=0.):
    "least sum of price Z - (1+shrink) T over all ways from the first edge to the last. `free` ends may be left out. Also the edges used"
    M = len(T) + 1; D = np.full(M, INF); D[0] = 0.; B = np.full(M, -1)
    for i in range(M - 1):
        if free[0] and D[i] >= 0: D[i] = 0.; B[i] = -1
        v = D[i] + price * Z[i] - (1 + shrink) * T[i]; s = slice(i + 1, i + 1 + len(v)); up = v < D[s]; D[s] = np.where(up, v, D[s]); B[s] = np.where(up, i, B[s])
    j = int(D.argmin()) if free[1] else M - 1; out = [j]
    while B[out[-1]] >= 0: out.append(int(B[out[-1]]))
    return D[j], out[::-1]


PRICES = np.r_[1 / NS, 10.**-np.arange(1, 8.6, .25)]


def separate(m, c0, d, f2, free, rounds=3):
    "P_d for all n, and the best edges at each of PRICES per number: dynamic programming on the coarse edges, then again with finer edges beside those that were used"
    T, Z = costs(c0, np.arange(len(c0.x)), d); P = []; used = []
    for i, price in enumerate(PRICES):
        shrink = price if i < len(NS) else 0.; best, p = path(T, Z, price, free, shrink); use = c0.x[p]; grain = c0.x
        for _ in range(rounds):
            if len(use) < 2: break
            k = np.searchsorted(grain, use); E = [use]
            for s in (-2, -1, 0, 1):
                a, b = grain[np.clip(k + s, 0, len(grain) - 1)], grain[np.clip(k + s + 1, 0, len(grain) - 1)]; E += [a, b] + ([a + (b - a) * q for q in (.25, .5, .75)] if s in (-1, 0) else [])
            E += [use[:-1] + np.diff(use) * q for q in (.2, .35, .5, .65, .8)]; E = clean(np.concatenate(E)); x = clean(np.r_[c0.x, E]); c = Cells(m, x); E = E[np.isin(E, x)]
            new, q = path(*costs(c, np.searchsorted(x, E), d, 60), price, free, shrink); gain = best - new
            if gain > 0: best, use = new, E[q]
            grain = x
            if gain < 3e-4 * (f2 + best): break
        P.append(f2 + best); used.append(tuple(use))
    return np.array(P[:len(NS)]), used


# ---------------------------------------------------------------- splines with free knots
class Splines:
    "knots have to be edges of the cells of c. Otherwise the quadrature is wrong"
    def __init__(s, c, d, f2): s.x = c.x; s.X, s.fw, s.d, s.f2, s.seen = c.X.ravel(), c.fw.ravel(), d, f2, {}
    def snap(s, e): e = np.asarray(e, float); j = np.clip(np.searchsorted(s.x, e), 1, len(s.x) - 1); return np.unique(np.where(e - s.x[j - 1] < s.x[j] - e, s.x[j - 1], s.x[j]))
    def loss(s, edges, cuts, open_=(False, False)):
        "for all n. The ends are cuts, or with `open_` the spline meets 0 smoothly there"
        key = (tuple(edges), tuple(cuts), open_)
        if key not in s.seen:
            d, e = s.d, np.asarray(edges); t = np.r_[[e[0]] * d, np.sort(np.r_[e, np.repeat([q for q in cuts if e[0] < q < e[-1]], d)]), [e[-1]] * d]; top = np.nextafter(e[-1], -INF); w = np.diff(e)[:, None]
            y = np.clip((e[:-1, None] + w * X8).ravel(), e[0], top); keep = slice(d * open_[0], len(t) - d - 1 - d * open_[1]); inside = (s.X >= e[0]) & (s.X <= e[-1])
            if keep.stop <= keep.start: s.seen[key] = np.full(len(NS), INF); return s.seen[key]
            B = BSpline.design_matrix(y, t, d).toarray()[:, keep] * np.sqrt((w * W8).ravel())[:, None]; g = np.linalg.norm(B, axis=0); R = np.linalg.qr(B / g, mode='r')
            P = solve_triangular(R, (BSpline.design_matrix(np.clip(s.X[inside], e[0], top), t, d).toarray()[:, keep] / g).T, trans='T', check_finite=False); f = s.fw[inside]; th = P @ f; b = th @ th
            s.seen[key] = s.f2 - b + ((P**2 @ f).sum() - b) / NS
        return s.seen[key]


def improve(S, e, cuts, o, k, R):
    "cut, smooth or drop one knot at a time, and move one knot at a time, as long as this helps"
    v = S.loss(e, cuts, o)[k]; R = R if len(R) <= 40 else R[:0]; step = .3
    for turn in range(4):
        old = v
        for r in sorted({*R, *(cuts if len(cuts) <= 25 else ())}):
            if not e[0] < r < e[-1]: continue
            more, less, cut, smooth = tuple(sorted({*e, r})), tuple(x for x in e if x != r), tuple(sorted({*cuts, r})), tuple(x for x in cuts if x != r)
            for e2, c2 in ((more, cut), (more, smooth), (less, smooth)):
                z = S.loss(e2, c2, o)[k]
                if z < v * (1 - 1e-6): e, cuts, v = e2, c2, z
        for j in range(len(e)) if len(e) <= 40 else ():
            if (j == 0 and not o[0]) or (j == len(e) - 1 and not o[1]) or e[j] in R: continue
            a = e[j] - e[j - 1] if j else e[1] - e[0]; b = e[j + 1] - e[j] if j < len(e) - 1 else a
            for y in S.snap([e[j] - step * a, e[j] + step * b]).tolist():
                if y in e or (j and y < e[j - 1]) or (j < len(e) - 1 and y > e[j + 1]): continue
                e2, c2 = e[:j] + (y,) + e[j + 1:], tuple(y if x == e[j] else x for x in cuts); z = S.loss(e2, c2, o)[k]
                if z < v * (1 - 1e-6): e, cuts, v = e2, c2, z; break
        step /= 2
        if v > old * (1 - 1e-4): break
    return v, e, cuts, o


def spline(m, c, d, f2, free, P, edges, few=5):
    "U_d, and for each n the knots and cuts (None if separate pieces are best)"
    x = c.x; E = np.unique(np.concatenate([q for q in edges if len(q) <= 60] or [x[:1]])); j = np.clip(np.searchsorted(x, E), 1, len(x) - 1); a, b = x[j - 1], x[j]
    S = Splines(Cells(m, clean(np.concatenate([x, E, *(a + (b - a) * q for q in (.25, .5, .75)), *(np.interp(j + q, np.arange(len(x)), x) for q in (-1.5, .5))]))), d, f2); jumps, sides = rough(m); R = np.array(sorted({x for x, *_ in jumps} | {x for x, sd, e, v in sides if e <= d})); R = R[(R > c.x[0]) & (R < c.x[-1])] if len(R) else R; cand = []
    R = S.snap(R) if len(R) else R; opens = [(a, b) for a in {False, free[0]} for b in {False, free[1]}]
    for e in edges:
        e = S.snap(e)
        if not 2 <= len(e) <= 250: continue
        snap = e.copy()
        for q in R:
            j = int(np.abs(snap - q).argmin())
            if 0 < j < len(e) - 1 and abs(snap[j] - q) < .3 * min(snap[j] - snap[j - 1], snap[j + 1] - snap[j]): snap[j] = q
        full = np.unique(np.r_[e, R[(R > e[0]) & (R < e[-1])]]) if len(R) < 60 else snap
        for k, q in ((e, ()), (snap, ()), (snap, R[np.isin(R, snap)]), (full, R)): cand += [(tuple(k), tuple(q), o) for o in opens]
    lo, hi = (m.lo if m.lo > -INF else cand[-1][0][0], m.hi if m.hi < INF else cand[-1][0][-1]) if cand else (0., 1.); w = 0. if m.domain == 'I' else hi - lo
    for k in (*range(1, 12), *np.geomspace(12, 90, 18).astype(int)):       # equal knots
        for c_ in (0, .15, .3) if w else (0,): cand += [(tuple(np.linspace(lo + c_ * w * free[0], hi - c_ * w * free[1], k + 1)), (), o) for o in opens]
    cand = [(tuple(S.snap(e).tolist()), tuple(S.snap(q).tolist()) if len(q) else (), o) for e, q, o in cand]; cand = [q for q in dict.fromkeys(cand) if len(q[0]) > 1]; L = np.array([S.loss(*a) for a in cand]); best = []; knots = []
    for k in range(len(NS)):
        o = np.argsort(L[:, k]); starts = [cand[o[0]]]; seen = {len(cand[o[0]][0])}
        for i in o[1:200]:                          # the best ones with other numbers of knots
            if L[i, k] > 1.5 * L[o[0], k] or len(seen) >= few: break
            if len(cand[i][0]) not in seen: starts.append(cand[i]); seen.add(len(cand[i][0]))
        starts = [q for q in starts if len(q[0]) <= 25] if len(starts[0][0]) <= 25 else starts[:1]
        if len(edges[k]) <= 25: e = tuple(S.snap(edges[k]).tolist()); starts += [(e, e[1:-1], q) for q in opens]
        B = [improve(S, *q, k, R) for q in starts]; v, *q = min(B, key=lambda q: q[0]) if B else (INF,); best.append(min(v, P[k])); knots.append(tuple(q) if v < P[k] else None)
    return np.array(best), knots


# ---------------------------------------------------------------- equal knots
def reach(m, t, f2, tol):
    "an interval that holds all but tol f2 of int f^2"
    q = np.cumsum(t.w * np.where(np.isfinite(t.f), t.f, 0)**2); q = q / q[-1]; a = m.lo if m.lo > -INF else t.x[np.searchsorted(q, tol)]; b = m.hi if m.hi < INF else t.x[min(np.searchsorted(q, 1 - tol), len(q) - 1)]
    for x in m.special(): a, b = min(a, x), max(b, x)
    return float(a), float(b)


def uniform_pieces(d):
    "the uniform B-spline of degree d on its d+1 cells, as polynomials in the place u in [0,1] within the cell"
    B = BSpline.basis_element(np.arange(d + 2.), extrapolate=False); u = (np.arange(d + 1) + .5) / (d + 1); return np.array([np.polynomial.polynomial.polyfit(u, B(j + u), d) for j in range(d + 1)])


def equal(m, x, d, f2, a, b, h, origin):
    "mean loss for all n on equal knots at distance h. At an end of the domain the cells begin there"
    closed = (m.lo > -INF, m.hi < INF); a0 = m.lo if closed[0] else a - (d + origin) * h; N = int(round((m.hi - a0) / h)) if closed[1] else int(np.ceil((b - a0) / h)) + d; e = a0 + h * np.arange(N + 1)
    if closed[1]: e[-1] = m.hi
    z = clean(np.r_[e, x[(x > e[0]) & (x < e[-1])]]); c = Cells(m, z); i = np.clip(np.searchsorted(e, z[:-1], side='right') - 1, 0, N - 1); u = (c.X - e[i][:, None]) / h; Q = uniform_pieces(d); k = N + d            # cell i has the functions i, ..., i+d
    val = [sum(Q[d - r][j] * u**j for j in range(d + 1)) for r in range(d + 1)]; first = 0 if closed[0] else d; last = k if closed[1] else N; rhs = np.zeros(k); A = np.zeros((d + 1, k))
    for r in range(d + 1):
        rhs += np.bincount(i + r, (val[r] * c.fw).sum(1), k)
        for s in range(r, d + 1): A[s - r] += np.bincount(i + r, (val[r] * val[s] * c.fw).sum(1), k)
    g = np.zeros((d + 1, d + 1)); y, w = legendre.leggauss(d + 1); y, w = (y + 1) / 2, w / 2; q = np.array([sum(Q[d - r][j] * y**j for j in range(d + 1)) for r in range(d + 1)]); g = h * (q * w) @ q.T
    def gram(N):
        G = np.zeros((d + 1, N + d))
        for r in range(d + 1):
            for s in range(r, d + 1): G[s - r, r:r + N] += g[r, s]
        return G
    G = gram(N)[:, first:last]; rhs, A = rhs[first:last], A[:, first:last]; n = last - first; t = solveh_banded(np.array([np.r_[G[j, :n - j], np.zeros(j)] for j in range(d + 1)]), rhs, lower=True) @ rhs
    Ns = min(N, 160); Gs = gram(Ns)[:, first:Ns + (d if closed[1] else 0)]; ns = Gs.shape[1]; F = sum(np.diag(Gs[j, :ns - j], j) + (np.diag(Gs[j, :ns - j], -j) if j else 0) for j in range(d + 1)); I = np.linalg.inv(F); tr = 0.
    for j in range(d + 1):                          # the inverse of the Gram matrix is constant along its diagonals, except near the ends
        v = np.diag(I, j)
        if n > ns: v = np.r_[v[:70], np.full(n - j - 140, v[len(v) // 2]), v[-70:]]
        tr += (1 + (j > 0)) * (v * A[j, :n - j]).sum()
    return f2 - t + (tr - t) / NS


def equal_unit(m, t, x, d, f2, low, step=1.035):
    a, b = reach(m, t, f2, 1e-4 * low / f2); rng = np.random.default_rng(0); H = []; L = []; S = m.hi - m.lo if m.domain == 'I' else 2 * (b - a); k = 1; best = INF
    while True:
        if m.domain == 'I': h = 1 / k; k = max(k + 1, int(k * step * rng.uniform(.99, 1.01)))
        else: h = S; S /= step * rng.uniform(.99, 1.01)
        if (b - a) / h > 4e5: break
        H.append(h); L.append(equal(m, x, d, f2, a, b, h, rng.uniform())); H_, L_ = np.array(H), np.array(L); best = min(best, L_[-7:, -1].mean()) if len(H) > 7 else INF
        if (tail := ((b - a) if m.domain == 'I' else 1 / f2) / (NS[-1] * h)) > 6 * best: break
    means = [L_[(H_ <= h * 1.0001) & (H_ >= h / 1.2)].mean(0) for h in H_ if h / 1.2 >= H_[-1]]; return np.min(means, 0), L_, H_


# ---------------------------------------------------------------- one bandwidth
def one_bandwidth(m, t, f2, low, open_=False, N=2**18):
    "least mean loss of the Gaussian kernel, by a cosine series on an interval. Reflection at the ends of the domain, or with `open_` none: then the interval is so wide that its ends do not matter"
    a, b = reach(m, t, f2, 1e-5 * low / f2); w = b - a; a, b = (a - 3 * w if open_ or m.lo == -INF else a), (b + 3 * w if open_ or m.hi == INF else b); S = b - a; F = m.cdf(np.linspace(a, b, N + 1)); p = np.diff(F); M = p.sum(); K = N // 4; k = np.arange(1, K)
    c = dct(p, type=2) / np.sqrt(2); A2 = (c[1:K] / np.sinc(k / (2 * N)))**2; v = M + c[2 * k] / np.sinc(k / N) / np.sqrt(2) - A2; rest = S * f2 - M**2 - A2.sum(); H = np.geomspace(3 / K, 2, 300); L = np.empty((len(H), len(NS)))
    for i, h in enumerate(H): q = min(K - 1, int(4 / h) + 9); l = np.exp(-(np.pi * k[:q] * h)**2 / 2); L[i] = (1 - l)**2 @ A2[:q] + A2[q:].sum() + rest + (l**2 @ v[:q] + M - M**2 + (1 - M) / (2 * np.sqrt(np.pi) * h)) / NS
    if (L.argmin(0) == 0).any(): return one_bandwidth(m, t, f2, low, open_, 2**23) if N < 2**23 else np.where(L.argmin(0) == 0, np.nan, L.min(0) / S)
    return L.min(0) / S


def units(m, M=600, which='VPUEK', t=None):
    t = t or Table(m); f2 = t.I(t.f**2); tg = dict(f2=f2, Theta=t.I(t.theta)); free = (m.lo == -INF, m.hi == INF); out = dict(f2=f2); x = mesh(m, t, M); c = Cells(m, x); low = f2 * 1e-4
    if 'V' in which: out['V'] = bins(m, t, tg)
    if 'P' in which:
        for d in (1, 3):
            out[f'P{d}'], edges = separate(m, c, d, f2, free)
            if 'U' in which: out[f'U{d}'], out[f'knots{d}'] = spline(m, c, d, f2, free, out[f'P{d}'], edges)
        low = max(out['P1'][-1], 1e-9 * f2)
    if 'E' in which:
        for d in (1, 3): out[f'E{d}'] = equal_unit(m, t, x, d, f2, low)[0]
    if 'K' in which:
        out['K'] = one_bandwidth(m, t, f2, low)
        if m.domain != 'R': out['Kopen'] = one_bandwidth(m, t, f2, low, True)
    return out
