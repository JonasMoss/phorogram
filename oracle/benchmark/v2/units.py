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
from scipy.linalg import cho_factor, cho_solve, solveh_banded
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, '..')]
from parts import INF
from curves import NS, V as bins, grid
from tags import Table, rough
X8, W8 = legendre.leggauss(8); X8, W8 = (X8 + 1) / 2, W8 / 2
PHI = [np.sqrt(2 * j + 1) * Polynomial(legendre.leg2poly([0] * j + [1]))(Polynomial([-1, 2])).coef for j in range(4)]; SQ = [np.convolve(p, p) for p in PHI]


# ---------------------------------------------------------------- moments and separate pieces
def clean(x): x = np.unique(x); x = x[(np.abs(x) < 1e40) & ((x == 0) | (np.abs(x) > 1e-40))]; return x[np.r_[True, np.diff(x) > 1e-15 * np.maximum(np.abs(x[1:]), 1e-25)]]


def mesh(m, t, M):
    "the edges of version 1, and quantiles of each part, so that narrow parts get their share, and places beside each part"
    q = np.linspace(0, 1, max(8, 400 // len(m.base)) + 1)[1:-1]; near = np.array([.05, .1, .2, .35, .5, .75, 1, 1.25, 1.5, 2, 2.5, 3, 4, 6, 9, 14]); E = [grid(m, t, M), m.quantiles(q)]
    if len(m.base) <= 40:
        for w, b, l, g in m.parts(): a, z = np.sort(l + g * b.ppf(np.array([1e-9, 1 - 1e-9]) if np.isfinite(b.hi - b.lo) else np.array([.01, .99]))); E += [a - (z - a) * near, z + (z - a) * near]
    x = clean(np.concatenate(E)); x = x[(x >= m.lo) & (x <= m.hi)]
    if m.domain == 'I': return x
    c, w = np.median(x), 1 / t.I(t.f**2); far = w * 1.4**np.arange(0, 1 + np.log(max(x[-1] - c, c - x[0], 2 * w) / w) / np.log(1.4)); y = np.r_[c - far, c + far]; return clean(np.r_[x, y[(y > x[0]) & (y < x[-1])]])


def value(m, c, d):
    "f at c + d, where d may be far below the last digit of c"
    return sum(w * b.pdf((c - l) / g + d / g) / abs(g) for w, b, l, g in m.parts())


class Cells:
    "f on fine cells: nodes X (one row per cell), weights times f, and moments about the left edge of each cell. Cells that `old` has too are copied"
    def __init__(s, m, x, old=None):
        s.x = x; a, b = x[:-1], x[1:]; s.X, s.fw, s.mom = np.empty((len(a), 8)), np.empty((len(a), 8)), np.empty((7, len(a))); new = np.ones(len(a), bool); s.sp = old.sp if old else np.array(m.special())
        if old: k = np.clip(np.searchsorted(old.x, a), 0, len(old.x) - 2); new = (old.x[k] != a) | (old.x[k + 1] != b); k = k[~new]; s.X[~new], s.fw[~new], s.mom[:, ~new] = old.X[k], old.fw[k], old.mom[:, k]
        if new.any(): s.X[new], s.fw[new], s.mom[:, new] = s.fill(m, a[new], b[new])
    def fill(s, m, a, b):
        w = b - a; sp = s.sp; near = lambda y: (np.abs(sp[np.clip(np.searchsorted(sp, y), 0, len(sp) - 1)] - y) <= 4e-16 * np.abs(y)) | (np.abs(sp[np.clip(np.searchsorted(sp, y) - 1, 0, len(sp) - 1)] - y) <= 4e-16 * np.abs(y)) if len(sp) else y != y
        L = near(a); R = near(b) & ~L; q = 12; W = np.tile(W8, (len(a), 1)); W[L | R] = q * X8**(q - 1) * W8; U = np.tile(X8, (len(a), 1)); U[L] = X8**q; X = a[:, None] + w[:, None] * U; X[R] = b[R][:, None] - w[R][:, None] * X8**q; U[R] = 1 - X8**q
        if len(sp): k = np.clip(np.searchsorted(sp, a), 1, max(len(sp) - 1, 1)) if len(sp) > 1 else np.ones(len(a), int); o = np.where(a - sp[k - 1] < sp[np.minimum(k, len(sp) - 1)] - b, sp[k - 1], sp[np.minimum(k, len(sp) - 1)])
        else: o = np.zeros(len(a))
        d = (a - o)[:, None] + w[:, None] * U; d[R] = (b - o)[R][:, None] - w[R][:, None] * X8**q; f = value(m, o[:, None], d); f = np.where(np.isfinite(f), f, 0); S = (f * W).sum(1) * w; p = m.cdf(b) - m.cdf(a); fix = np.where(S > 0, p / np.where(S > 0, S, 1), 1); bad = (np.abs(fix - 1) > .2) & (p > 1e-13)
        if bad.any(): raise ValueError(f'the nodes miss mass in {bad.sum()} cells, the first at {a[bad][0]}')
        fw = f * W * w[:, None] * np.where(np.abs(fix - 1) < .2, fix, 1)[:, None]; return X, fw, np.array([(fw * (w[:, None] * U)**k).sum(1) for k in range(7)])


def costs(c, idx, d, span=None):
    "for pieces between the edges idx[i] and idx[i+1+j], in row i and column j: sum t^2, and sum int p^2 f"
    x = c.x[idx]; a, b = idx[0], idx[-1]; n = len(idx) - 1; span = min(span or n, n); K = range(2 * d + 1); D = c.x[a:b] - np.repeat(x[:-1], np.diff(idx)); shift = lambda D, M: [sum(comb(k, j) * D**(k - j) * M[j] for j in range(k + 1)) for k in K]
    one = np.add.reduceat(np.array(shift(D, c.mom[:, a:b])), idx[:-1] - a, axis=1); T, Z = np.zeros((n, span)), np.zeros((n, span)); S = np.zeros((2 * d + 1, n))               # one: moments of each interval about its left edge
    for l in range(span):
        m = n - l; S = S[:, :m] + shift(x[l:n] - x[:m], one[:, l:]); w = x[l + 1:] - x[:m]; mu = S / w**np.arange(2 * d + 1)[:, None]; T[:m, l] = sum((PHI[j] @ mu[:j + 1])**2 for j in range(d + 1)) / w; Z[:m, l] = sum(SQ[j] @ mu[:2 * j + 1] for j in range(d + 1)) / w
    return T, Z


def path(T, Z, price, free, shrink=0.):
    "least sum of price Z - (1+shrink) T over all ways from the first edge to the last. `free` ends may be left out. Also the edges used"
    n, span = T.shape; C = price * Z - (1 + shrink) * T; D = np.full(n + 1, INF); D[0] = 0.; B = np.full(n + 1, -1)
    for i in range(n):
        if free[0] and D[i] >= 0: D[i] = 0.; B[i] = -1
        k = min(span, n - i); v = D[i] + C[i, :k]; s = D[i + 1:i + 1 + k]; up = v < s; s[up] = v[up]; B[i + 1:i + 1 + k][up] = i
    j = int(D.argmin()) if free[1] else n; out = [j]
    while B[out[-1]] >= 0: out.append(int(B[out[-1]]))
    return D[j], out[::-1]


PRICES = np.r_[1 / NS, 10.**-np.arange(1, 10.3, .15)]            # smooth splines want their knots closer together than separate pieces do, so this goes far below 1e-6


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
            E += [use[:-1] + np.diff(use) * q for q in (.2, .35, .5, .65, .8)]; E = clean(np.concatenate(E)); x = clean(np.r_[c0.x, E]); c = Cells(m, x, c0); E = E[np.isin(E, x)]
            new, q = path(*costs(c, np.searchsorted(x, E), d, 60), price, free, shrink); gain = best - new
            if gain > 0: best, use = new, E[q]
            grain = x
            if gain < 3e-4 * (f2 + best): break
        P.append(f2 + best); used.append(tuple(use))
    return np.array(P[:len(NS)]), used


# ---------------------------------------------------------------- splines with free knots
class Splines:
    "knots have to be edges of the cells of c"
    def __init__(s, c, d, f2):
        s.x, s.mom, s.d, s.f2, s.seen = c.x, c.mom, d, f2, {}; s.u = (np.arange(d + 1) + .5) / (d + 1); s.inv = np.linalg.inv(np.vander(s.u, d + 1, increasing=True)); k = np.arange(2 * d + 1); s.hilbert = 1 / (1. + k)
    def snap(s, e): e = np.asarray(e, float); j = np.clip(np.searchsorted(s.x, e), 1, len(s.x) - 1); return np.unique(np.where(e - s.x[j - 1] < s.x[j] - e, s.x[j - 1], s.x[j]))
    def loss(s, edges, cuts, open_=(False, False)):
        "for all n. The ends are cuts, or with `open_` the spline meets 0 smoothly there"
        key = (tuple(edges), tuple(cuts), open_)
        if key not in s.seen:
            d, e = s.d, np.asarray(edges); N = len(e) - 1; J = np.searchsorted(s.x, e); w = np.diff(e); a, b = J[0], J[-1]; D = s.x[a:b] - np.repeat(e[:-1], np.diff(J)); at = J[:-1] - a; pw = [1.]
            for _ in range(2 * d): pw.append(pw[-1] * D)
            mu = np.array([np.add.reduceat(sum(comb(k, j) * pw[k - j] * s.mom[j, a:b] for j in range(k + 1)), at) / w**k for k in range(2 * d + 1)])                             # moments of f in the place u in [0,1] of each interval
            t = np.r_[[e[0]] * d, np.sort(np.r_[e, np.repeat([q for q in cuts if e[0] < q < e[-1]], d)]), [e[-1]] * d]; n = len(t) - d - 1; B = BSpline.design_matrix((e[:-1, None] + w[:, None] * s.u).ravel(), t, d)
            col = B.indices.reshape(N, d + 1, d + 1)[:, 0]; C = np.einsum('ju,iur->irj', s.inv, B.data.reshape(N, d + 1, d + 1)); rhs = np.zeros(n); G = np.zeros((n, n)); A = np.zeros((n, n))      # C: the B-splines r on interval i, as polynomials in u
            np.add.at(rhs, col, np.einsum('irj,ji->ir', C, mu[:d + 1])); q = np.arange(d + 1)[:, None] + np.arange(d + 1); ij = (np.repeat(col, d + 1, 1).ravel(), np.tile(col, (1, d + 1)).ravel())
            np.add.at(G, ij, (np.einsum('irj,isk,jk->irs', C, C, s.hilbert[q], optimize=True) * w[:, None, None]).ravel()); np.add.at(A, ij, np.einsum('irj,isk,jki->irs', C, C, mu[q], optimize=True).ravel())
            k = slice(d * open_[0], n - d * open_[1])
            if k.stop <= k.start: s.seen[key] = np.full(len(NS), INF); return s.seen[key]
            g = 1 / np.sqrt(np.diag(G)[k]); F = cho_factor(G[k, k] * g * g[:, None], check_finite=False); r = rhs[k] * g; y = r @ cho_solve(F, r, check_finite=False); s.seen[key] = s.f2 - y + (np.trace(cho_solve(F, A[k, k] * g * g[:, None], check_finite=False)) - y) / NS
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
    S = Splines(Cells(m, clean(np.concatenate([x, E, *(a + (b - a) * q for q in (.25, .5, .75)), *(np.interp(j + q, np.arange(len(x)), x) for q in (-1.5, .5))])), c), d, f2); jumps, sides = rough(m); R = np.array(sorted({x for x, *_ in jumps} | {x for x, sd, e, v in sides if e <= d})); R = R[(R > c.x[0]) & (R < c.x[-1])] if len(R) else R; cand = []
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
