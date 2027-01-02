"""The loss int (fhat - f)^2 of any density estimate, over the domain of f. By an AI agent. No human has read this.

    from loss import Pieces, Function, loss
    value, error, status = loss(m, Pieces(edges, coef))            # m is a parts.Density
    value, error, status = loss(m, Function(f, breaks, width, support, mass))

An estimate has to say what it is, since no quadrature is safe for a function it knows nothing about. status is 'ok', 'infinite', or 'failed: ...' with the reason. After a failure the value is nan.
error bounds the value if the quadrature on the halves of a cell is better than on the cell, which is an estimate and not a proof.

Pieces: loss = int f^2 + int fhat (fhat - 2f), with the second integral piece by piece. Its error is about 1e-15 of int f^2, and that of int f^2 from Table mostly the same, but
up to 1e-12 for the heaviest tails and for poles moved by 1e-10. So a loss below that is only known to be small. Function has no such limit.
Function: (fhat - f)^2 itself is integrated. Each value of f is right to the last digits also beside a pole, since places are kept as c + d. So int fhat f needs no care of its own, nothing cancels when the loss is small,
int f^2 is not needed, and there is one integral to refine instead of three. Sums over the parts of f with their quantiles would lose digits for small losses, and would need a mesh for each part."""
import functools, os, sys
from collections import namedtuple
import numpy as np
from numpy.polynomial import legendre
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from tags import Table
Loss = namedtuple('Loss', 'value error status')
INF, MOST = np.inf, 4_000_000                                                          # the largest number of cells
GAUSS = legendre.leggauss(8); GAUSS = (GAUSS[0] + 1) / 2, GAUSS[1] / 2
_u = np.arange(-91, 54) / 16; _s = np.pi * np.sinh(_u); _t = 1 / (1 + np.exp(-_s))     # tanh-sinh on [0,1], from 1e-203 on: for a cell with a singular point at 0
DOUBLE = _t, np.pi * np.cosh(_u) * _t / (1 + np.exp(_s)) / 16
_v = _u[0] - 1 / 32; CUT, _a, _b = np.pi * np.sinh(_v) - _s[0], np.pi * np.sinh(_v), np.pi * np.cosh(_v)      # the sum starts at the fraction exp(CUT) of its first node


class Pieces:
    "coef[i, j]: coefficient of the orthonormal Legendre polynomial of degree j on [edges[i], edges[i+1]]. Zero outside the edges"
    def __init__(s, edges, coef):
        s.edges = np.asarray(edges, float); s.coef = np.asarray(coef, float); s.coef = s.coef.reshape(len(s.coef), -1); s.h = np.diff(s.edges)
        if len(s.coef) != len(s.h) or not (s.h > 0).all() or not np.isfinite(s.edges).all() or not np.isfinite(s.coef).all(): raise ValueError('Pieces: the edges have to be finite and increase, with one row of finite coefficients for each piece')
    def at(s, i, y):
        "the value on piece i at the distance y from its left edge"
        h = s.h[i]; z = 2 * y / h - 1; c = s.coef[i]; p, q = np.ones_like(z), z; v = c[..., 0] * p
        for j in range(1, s.coef.shape[1]): v = v + np.sqrt(2 * j + 1) * c[..., j] * q; p, q = q, ((2 * j + 1) * z * q - j * p) / (j + 1)
        return v / np.sqrt(h)
    def f(s, c, d):
        x = c + d; i = np.searchsorted(s.edges, x, side='right') - 1; i = i - ((s.edges[i] == x) & ((c - x) + d < 0)); j = np.clip(i, 0, len(s.h) - 1)
        return np.where(i == j, s.at(j, (c - s.edges[j]) + d), 0.)
    def function(s): return Function(s.f, [(e, 0., 0.) for e in s.edges], s.h, (s.edges[0], s.edges[-1]), float(s.coef[:, 0] @ np.sqrt(s.h)))


def histogram(edges, heights): return Pieces(edges, np.asarray(heights, float) * np.sqrt(np.diff(edges)))


class Function:
    """f(c, d): value at c + d, for arrays of points c and offsets d. d matters only if fhat has a pole, and may be 1e-300.
    breaks: list of (c, a_left, a_right). On that side of c, fhat behaves like |x-c|^-a. a = 0 if it is bounded. List poles, jumps, and as many kinks as is convenient
    width: the smallest length on which fhat changes. A number, a function of x, or one number per cell between the breaks, which then are sorted and contain the ends of the support.
        A function is asked at the ends and the middle of cells, so narrow places need a break as well
    support: fhat = 0 outside. If an end is infinite, there has to be a break, and beyond the last one fhat is a plain tail: it changes on the scale of the distance to that break, or of the width if that is larger
    mass: the integral of fhat over its support, if known. It is compared, and a difference is a failure"""
    def __init__(s, f, breaks, width, support, mass=None): s.f, s.breaks, s.width, s.support, s.mass = f, list(breaks), width, support, mass
    def pieces(s, edges, degree):
        "the projection on pieces, by Gauss quadrature with 12 nodes in each, for tests"
        e = np.asarray(edges, float); h = np.diff(e); z, w = legendre.leggauss(12); d = h[:, None] * (z + 1) / 2; y = s.f(np.repeat(e[:-1], 12), d.ravel()).reshape(d.shape)
        return Pieces(e, (y * w) @ legendre.legvander(z, degree) * np.sqrt(h[:, None] * (2 * np.arange(degree + 1) + 1)) / 2)


# ---------------------------------------------------------------- f
def value(m, c, d):
    "f at c + d. A part whose support is not met costs nothing"
    y = np.zeros(d.shape)
    for w, b, l, g in m.parts():
        t = (c - l) / g + d / g; lo, hi = t.min(), t.max()
        if hi >= b.lo and lo <= b.hi: y += w / abs(g) * (b._pdf(t) if lo >= b.lo and hi <= b.hi else b.pdf(t))
    return y


@functools.lru_cache(64)
def mesh(m):
    "places where cells for f should end, among them quantiles of each part, so that no narrow part is missed, and powers of 4 in the tails. And {point: [a_left, a_right]} where f is not smooth from that side: f is like |x-c|^-a there, a < 0 for a cusp"
    k = 2.**-np.arange(1, 51); far = 4.**np.arange(510) if INF in (m.hi, -m.lo) else np.zeros(0); P = set(m.special()); S = {}
    for w, b, l, g in m.parts():
        q = b.ppf(np.r_[k, 1 - k, np.arange(1, 16) / 16]); q = q[np.isfinite(q)]; P |= {float(l + g * t) for t in [*b.mesh, *q, *far[far < q.max()], *-far[far < -q.min()]]}
        for t, side, e in b.pts:
            x = float(l + g * t); P.add(x)
            if not (e > 0 and e == int(e)): a = S.setdefault(x, [np.nan, np.nan]); j = int(side * g > 0); a[j] = np.fmax(a[j], -e)
    P = np.array(sorted(P)); return P[np.isfinite(P) & (P >= m.lo) & (P <= m.hi)], S


@functools.lru_cache(64)
def square(m):
    "int f^2"
    t = Table(m); return t.I(t.f**2)


# ---------------------------------------------------------------- cells and quadrature
def cells(P, near, *singular):
    """a cell between any two neighbours in P: rows c, a, w, p, i. It is the set of c + a + w t, 0 < t < 1, and i is the number of the left neighbour.
    If an end is singular, c is that end, a = 0, w points away from it, and p is the largest exponent there. Otherwise p = nan, and c is the nearest of 0, the singular points and the points `near`"""
    L, R = np.full((2, len(P)), np.nan)
    for S in singular:
        if S:
            x = np.array(list(S)); q = np.array(list(S.values()), float); j = np.searchsorted(P, x); ok = j < len(P); ok[ok] = P[j[ok]] == x[ok]
            np.fmax.at(L, j[ok], q[ok, 0]); np.fmax.at(R, j[ok], q[ok, 1])
    A = np.unique(np.r_[0., near, P[~np.isnan(L) | ~np.isnan(R)]]); x, w, p, q = P[:-1], np.diff(P), R[:-1], L[1:]; i = np.arange(len(w)); mid = x + w / 2
    j = np.clip(np.searchsorted(A, mid), 1, max(len(A) - 1, 1)) if len(A) > 1 else 0; c = np.where(mid - A[j - 1] < A[j] - mid, A[j - 1], A[j]) if len(A) > 1 else 0 * x
    l, r = ~np.isnan(p), ~np.isnan(q); h = np.where(l & r, w / 2, w); o = 0 * x; n = o + np.nan
    return np.concatenate([np.array(v).T for v in ([y[~l & ~r] for y in (c, x - c, w, n, i)], [y[l] for y in (x, o, h, p, i)], [y[r] for y in (P[1:], o, -h, q, i)])])


def halves(C):
    "first and second halves, one after the other. Only the first one keeps the singular point"
    H = np.repeat(C, 2, 0); H[:, 2] /= 2; H[1::2, 1] += H[1::2, 2]; H[1::2, 3] = np.nan; return H


def rule(G, C, q):
    "integrals of both components of G over each cell, and the error at a singular end, where the first component is like |x-c|^-(q p)"
    I, E = np.empty((2, len(C))), np.zeros(len(C)); s = ~np.isnan(C[:, 3])
    for on, (t, w), size in ((~s, GAUSS, 30000), (s, DOUBLE, 2000)):
        on = np.nonzero(on)[0]
        for k in range(0, len(on), size):
            j = on[k:k + size]; D = C[j]; g = G(D, t); I[:, j] = (g @ w) * np.abs(D[:, 2])
            if w is DOUBLE[1]:              # what is missing below the first node, by the power law. The power seen at the two first nodes has to agree
                r = np.maximum(1 - q * np.maximum(D[:, 3], 0), 1e-9); y = g[0][:, 0] * t[0] * np.abs(D[:, 2]); z = 1 + np.log(np.abs(g[0][:, 0] / g[0][:, 1])) / (_s[0] - _s[1]); z[~np.isfinite(z)] = 1
                add = lambda r: np.abs(y) * np.exp(CUT * r) * (1 / r - (r * _b**2 + _a) / 6144); I[0, j] += np.sign(y) * add(r); E[j] = np.where(z > 0, np.abs(add(z) - add(r)) + np.abs(y) * (r * _b + 1)**3 * _b * 2e-8, INF)
    return I, E


def integrate(G, C, goal, q):
    "both integrals and their errors. Cells are halved until the errors add up to less than goal(integrals)"
    I, _ = rule(G, C, q); H = halves(C); J, E = rule(G, H, q); why = ''
    for step in range(200):
        e = np.abs(I - J[:, ::2] - J[:, 1::2]); e[0] += E[::2]; v, err = J.sum(1), e.sum(1); g = goal(v)
        if not np.isfinite(v).all(): why = 'a value is not finite'; break
        if (err <= g).all(): break
        low = np.abs(J); low[0] += (q == 1) * low[1]; bad = (e > np.maximum(g[:, None] / (2 * len(C)), 1e-13 * (low[:, ::2] + low[:, 1::2]))).any(0); two = np.repeat(bad, 2)
        if not bad.any(): why = 'rounding is larger than the error allowed'; break      # f may have 13 digits only
        if len(C) + bad.sum() > MOST: why = 'too many cells'; break
        new = H[two]; K = halves(new); Jn, En = rule(G, K, q)
        C = np.concatenate([C[~bad], new]); I = np.concatenate([I[:, ~bad], J[:, two]], 1); H = np.concatenate([H[~two], K]); J = np.concatenate([J[:, ~two], Jn], 1); E = np.concatenate([E[~two], En])
    else: why = 'the quadrature does not settle'
    return v, err, why


# ---------------------------------------------------------------- the loss
def loss(m, fhat, f2=None, tol=1e-3):
    """value, error, status. f2 = int f^2 is used for Pieces only. Give it with all digits (numbers.tsv has 7) or leave it out. Its own error is not in `error`.
    The value is 'ok' if the error is below tol times the loss, or below 1e-12 int f^2"""
    with np.errstate(all='ignore'): return (of_pieces if isinstance(fhat, Pieces) else of_function)(m, fhat, f2, tol)


def of_pieces(m, h, f2, tol):
    f2 = square(m) if f2 is None else f2; P, S = mesh(m); lo, hi = max(m.lo, h.edges[0]), min(m.hi, h.edges[-1])
    if not np.isfinite(f2): return Loss(INF, 0., 'infinite')
    if lo >= hi: return Loss(f2, 0., 'ok')
    P = np.union1d(np.r_[lo, hi, h.edges[(h.edges > lo) & (h.edges < hi)]], P[(P > lo) & (P < hi)]); C = cells(P, m.loc, S); C[:, 4] = np.searchsorted(h.edges, P[:-1], side='right')[C[:, 4].astype(int)] - 1
    def G(C, t):
        c, a, w, _, i = C.T[:, :, None]; i = i.astype(int); d = w * t; y = h.at(i, (c - h.edges[i]) + a + d); return np.array([y * (y - 2 * value(m, c, a + d)), y * y])
    v, err, why = integrate(G, C, lambda v: 1e-14 * (f2 + v[1]) * np.array([1, INF]), 1); z = max(f2 + v[0], 0.); err = err[0] + 1e-15 * (f2 + v[1])
    return Loss(z, err, 'ok') if err <= max(tol * z, 1e-12 * f2) else Loss(np.nan, err, f"failed: {why or 'the error is too large'}, value {z:.6g}")


def of_function(m, h, f2, tol):
    fail = lambda s: Loss(np.nan, INF, 'failed: ' + s); P, S = mesh(m); lo, hi = h.support; B = np.array(sorted({float(b[0]) for b in h.breaks})); A = {}
    for c, a, b in h.breaks:
        if m.lo < c <= m.hi and a >= .5 and lo < c <= hi or m.lo <= c < m.hi and b >= .5 and lo <= c < hi: return Loss(INF, 0., 'infinite')
        if a or b: A[float(c)] = [a or np.nan, b or np.nan]
    if any(x[j] >= .5 and l < c < r for c, x in S.items() for j, l, r in ((0, m.lo, INF), (1, -INF, m.hi))): return Loss(INF, 0., 'infinite')
    if not lo < hi: return fail('the support is empty')
    if INF in (hi, -lo) and not len(B): return fail('an infinite support needs a break')
    far = 4.**np.arange(-10, 250); w0 = np.min(h.width) if not callable(h.width) else None
    tails = [x for end, b, sg in ((lo, B[:1], -1), (hi, B[-1:], 1)) if np.isinf(end) for x in b + sg * far * (w0 or float(np.ravel(h.width(b))[0]))]
    Q = np.r_[B, tails, [x for x in (lo, hi) if np.isfinite(x)]]; P = np.unique(np.r_[P, Q[(Q >= lo) & (Q <= hi)], m.lo if np.isfinite(m.lo) else P[0], m.hi if np.isfinite(m.hi) else P[-1]])
    C = cells(P, np.r_[m.loc, B], S, A); x = P[C[:, 4].astype(int)]; inside = (x >= lo) & (x < hi); C[:, 4] = inside + 2 * ((x >= m.lo) & (x < m.hi))      # 1: fhat is not zero, 2: in the domain of f
    def width(x):
        w = np.broadcast_to(np.asarray(h.width(x) if callable(h.width) else h.width, float), x.shape) if np.ndim(h.width) == 0 else np.asarray(h.width, float)[np.clip(np.searchsorted(B, x, side='right') - 1, 0, len(B) - 2)]
        if np.isinf(lo): w = np.maximum(w, B[0] - x)
        return np.maximum(w, x - B[-1]) if np.isinf(hi) else w
    if np.ndim(h.width) == 1 and len(h.width) != len(B) - 1: return fail('the number of widths is not the number of cells between breaks')
    keep, D = [], np.r_[-INF, sorted(x for x in {**S, **A} if np.isfinite([*S.get(x, [np.nan]), *A.get(x, [np.nan])]).any()), INF]
    while len(C):                                            # no cell is wider than two widths, or than three times its distance from a singular point that it does not touch
        x = C[:, :1] + C[:, 1:2] + C[:, 2:3] * [0, .5, 1]; on = C[:, 4] % 2 == 1; w = np.full(len(C), INF); y = x[on][:, 1:2] if np.ndim(h.width) == 1 else x[on]; w[on] = 2 * width(y.ravel()).reshape(y.shape).min(1)
        if not (w > 0).all(): return fail('a width is not positive')
        a, b = x[:, [0, 2]].min(1), x[:, [0, 2]].max(1); d = np.minimum(*(np.where(y > 0, y, INF) for y in (a - D[np.searchsorted(D, a, side='right') - 1], D[np.searchsorted(D, b)] - b)))
        big = np.abs(C[:, 2]) > np.where(np.isnan(C[:, 3]), np.minimum(w, 3 * d), w); keep.append(C[~big]); C = halves(C[big])
        if sum(map(len, keep)) + len(C) > MOST: return fail('too many cells')
    C = np.concatenate(keep); f2 = square(m) if f2 is None else f2; big = lambda v: max(1., abs(v[1]))
    def G(C, t):
        c, a, w, _, i = C.T[:, :, None]; d = a + w * t; c = np.broadcast_to(c, d.shape); i = i[:, 0]; y = np.zeros(d.shape); on = i % 2 == 1
        if on.any(): y[on] = np.reshape(h.f(c[on].ravel(), d[on].ravel()), (-1, len(t)))
        return np.array([(y - value(m, c, d))**2 * (i[:, None] >= 2), y])
    v, err, why = integrate(G, C, lambda v: np.array([max(tol * v[0], 1e-14 * f2), 1e-5 * big(v) if h.mass is not None else INF]), 2)
    if why: return Loss(np.nan, err[0], f'failed: {why}, value {v[0]:.6g}')
    if h.mass is not None and not abs(v[1] - h.mass) <= 1e-7 * big(v) + err[1]: return Loss(np.nan, err[0], f'failed: the mass is {v[1]:.9g} and not {h.mass:.9g}, value {v[0]:.6g}')
    return Loss(v[0], err[0], 'ok')
