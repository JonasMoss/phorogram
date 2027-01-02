"""Tags of a density on its declared domain: rough points, class tags, integrals, and the rule of each problem."""
import numpy as np
from parts import INF, DOMAINS


# ---------------------------------------------------------------- rough points
def place(x):
    for j in range(24):
        if x * 2**j == int(x * 2**j): return 'dyadic'
    return 'rational' if any(abs(x * q - round(x * q)) < 1e-13 * q for q in range(3, 65)) else 'other'


def rough(m):
    """jumps [(x, size)], and the sides [(x, side, e, value)] of all points where f is not smooth and flat or sloped on both sides:
    poles (e < 0), cusps and zeros (e < 1), kinks (e = 1), and zeros or flat points of higher order that the parts list"""
    jumps, sides = [], []; K = 1e-12 * sum(w / g**2 for w, b, l, g in m.parts()); zero = 1e-12 * sum(w / abs(g) for w, b, l, g in m.parts())
    for x in m.special():
        S = {}
        for sd in (-1, 1):
            if (x == m.lo and sd < 0) or (x == m.hi and sd > 0): continue
            v, k, E = m.beside(x, sd); low = [e for e in E if e < 1]
            if low and min(low) < 0: S[sd] = (INF, None, min(low))
            elif low: S[sd] = (v if v > zero else 0., None, min(low))
            else: S[sd] = (v if v > zero else 0., k, None) if abs(k) > K else (v if v > zero else 0., 0., max([e for e in E if e > 1], default=None))
        if len(S) == 2 and max(S[1][0], S[-1][0]) < INF and abs(S[1][0] - S[-1][0]) > 1e-9 * max(S[1][0], S[-1][0]):
            jumps.append((x, S[1][0] - S[-1][0]))
        kink = len(S) == 2 and S[1][1] is not None and S[-1][1] is not None and abs(S[1][1] - S[-1][1]) > K + 1e-9 * max(abs(S[1][1]), abs(S[-1][1]))
        for sd, (v, k, e) in S.items():
            if e is not None and e < 1: sides.append((x, sd, e, v))
            elif v == 0 and k: sides.append((x, sd, 1., 0.))
            elif kink: sides.append((x, sd, 1., v))
            elif e is not None and e > 1 and (v == 0 or m.lo < x < m.hi) and np.isfinite(e): sides.append((x, sd, e, v))
    return jumps, sides


def roughness(jumps, sides, over=None):
    "p*, and whether V_{p*}(f^2) is finite. None if no p works"
    P = [(1., True)] if jumps else []
    for x, sd, e, v in sides:
        if e < 0: P.append((None, False) if e <= -.25 else (1 / (1 - 2 * e), False))
        elif v > 0 and e < 1: P.append((1 / (1 - e), False))
        elif v == 0 and e < .5: P.append((1 / (1 - 2 * e), False))
    if over and over < INF: P.append((over, False))
    if any(p is None for p, _ in P): return None, None
    return min(P, default=(INF, None))


# ---------------------------------------------------------------- integrals
def breaks(m):
    "special points, mesh points, quantiles of the parts and places where f' changes sign"
    B = set(m.special())
    for w, b, l, g in m.parts(): B |= {float(l + g * t) for t in b.mesh}
    B |= {float(q) for q in m.quantiles(np.array([.1, .5, .9]))}
    for w, b, l, g in m.parts():                                    # a part that is narrow among the others still gets its own breaks
        if not b.mesh and (b.hi == INF or b.lo == -INF): B |= {float(l + g * t) for t in b.ppf(np.array([.001, .05, .5, .95, .999])) if abs(t) < 1e30}
    q = m.quantiles(np.linspace(.0005, .9995, 300)); q = np.unique(np.r_[q[np.abs(q) < 1e280], sorted(B)]); mid = q[:-1] + .4871 * np.diff(q); h = m.at(mid, 0.)[1]
    cells = []
    for i in np.nonzero(h[1:] * h[:-1] < 0)[0]:
        lo, hi, x = mid[i], mid[i + 1], q[i + 1]; e = 1e-9 * (hi - lo)
        cells += [(lo, x - e), (x + e, hi)] if x in B else [(lo, hi)]                 # the change may be at the break itself, as at a kink
    if cells:
        sign = lambda x: np.sign(m.at(x, 0.)[1])
        with np.errstate(all='ignore'):
            lo, hi = np.array(cells).T; a = sign(lo); ok = a * sign(hi) < 0; lo, hi, a = lo[ok], hi[ok], a[ok]
            for _ in range(60): x = (lo + hi) / 2; go = sign(x) * a > 0; lo, hi = np.where(go, x, lo), np.where(go, hi, x)
        B |= {float(x) for x in (lo + hi) / 2}
    B = np.array(sorted(B)); return B[np.r_[True, np.diff(B) > 1e-14 * np.maximum(1, np.abs(B[1:]))]]


def nodes(m, N=200):
    "double exponential quadrature between the breaks. Points are c + d, weights W"
    B = breaks(m); N = N if len(B) < 300 else 60
    u = np.linspace(-6.1, 6.1, N + 1); s = np.pi * np.sinh(u); e = 1 / (1 + np.exp(np.minimum(np.abs(s), 705))); w = (u[1] - u[0]) * np.pi * np.cosh(u) * e * (1 - e)
    L = np.diff(B)[:, None]; left = u < 0
    C = [np.where(left, B[:-1, None], B[1:, None]).ravel()]; D = [np.where(left, L * e, -L * e).ravel()]; W = [(L * w).ravel()]
    v = np.linspace(-6, 6, 4 * N + 1); ex = np.exp(np.clip(np.pi / 2 * np.sinh(v), -700, 640)); we = (v[1] - v[0]) * np.pi / 2 * np.cosh(v) * ex; sc = min(max(L.max(initial=0), 1e-3), 1e6)
    if m.lo == -INF: C.append(0 * v + B[0]); D.append(-sc * ex[::-1]); W.append(sc * we[::-1])
    if m.hi == INF: C.append(0 * v + B[-1]); D.append(sc * ex); W.append(sc * we)
    return np.concatenate(C), np.concatenate(D), np.concatenate(W)


class Table:
    "values of f, f' and theta at the nodes, sorted by place"
    def __init__(s, m, N=200):
        c, d, w = nodes(m, N)
        with np.errstate(all='ignore'):
            f, g = m.at(c, d); ok = np.isfinite(f) & np.isfinite(g) & np.isfinite(c + d) & np.isfinite(w); c, d, w, f, g = (z[ok] for z in (c, d, w, f, g))
            o = np.lexsort((d, c + d)); s.x, s.w, s.f, s.g = (c + d)[o], w[o], f[o], np.abs(g[o]); s.off = (np.abs(d) > 1e-12 * np.maximum(1, np.abs(c)))[o]; lf, lg = np.log(s.f), np.log(s.g); on = (s.f > 0) & (s.g > 1e-300)          # below this doubles lose digits
            s.theta = np.where(on, np.exp((2 * lg - lf) / 3), 0.); s.cost = np.where(on, np.exp((lf + lg) * 2 / 3), 0.); s.b = np.where(on, np.exp((lf + lg) / 3), 0.)
            s.fisher = np.where(on, np.exp(2 * lg - lf), 0.)
        if not any(isinstance(b.tail, tuple) for b in m.base) and abs(s.I(s.f) - 1) > 1e-6: raise ValueError(f'the quadrature misses mass: it finds {s.I(s.f):.8f}')
    def I(s, y):
        with np.errstate(all='ignore'): z = s.w * y
        return float(z[np.isfinite(z)].sum())


def turns(f):
    "changes of direction along the sorted values"
    with np.errstate(all='ignore'): d = np.diff(f); a = np.sign(np.where(np.abs(d) > 1e-11 * np.maximum(f[1:], f[:-1]), d, 0))
    a = a[a != 0]; return int((a[1:] != a[:-1]).sum())


def tags(m, tab=None):
    t = tab or Table(m); jumps, sides = rough(m); ex = [q[2] for q in sides]; over = min([b.pstar for b in m.base if b.pstar is not None], default=None)
    wig = over is not None and over < 1; p, at = roughness(jumps, sides, over); emin = min(ex, default=INF)
    L2, Jfin, H1 = emin > -.5, emin > -.25, not jumps and emin > .5 and (over is None or over > 2)
    S = H1 and emin >= 1 and all(b.zigzag is None or b.zigzag[1] > b.zigzag[0] + 1.5 for b in m.base)       # endless corners: their squared slopes have to add up
    f2, J = t.I(t.f**2) if L2 else INF, t.I(t.cost) if Jfin else INF
    tail = [b.tail for b in m.base if b.tail is not None and INF in (b.hi, -b.lo)]; power = [a for a in tail if isinstance(a, float)]; logs = [a[1] for a in tail if isinstance(a, tuple)]
    Th, B = t.I(t.theta), t.I(t.b)
    for (w, b, l, g) in m.parts():            # the far tail of (p-1)/(y log^p y), where quadrature stops too early
        if isinstance(b.tail, tuple):
            q = b.tail[1]; Y = np.sort((t.x[t.w * t.b > 0] - l) / g)[-2:]; X = np.log(Y); X = X[1] + (X[1] - X[0]) / 2; c = w * (q - 1); far = lambda a, z: z**(1 - a) / (a - 1) if a > 1 else INF
            Th = Th + c**(1 / 3) * (far(q / 3, X) + (2 * q / 3) * X**(-q / 3) / (q / 3)) if q > 3 else INF
            B = B + c**(2 / 3) * (far(2 * q / 3, X) + (q / 3) * X**(-2 * q / 3) / (2 * q / 3)) if q > 1.5 else INF
    J = 0. if Jfin and J < 1e-12 else J; R = t.I(t.g**2) if H1 else INF; flat = float((t.w * t.f)[(t.g == 0) & (np.abs(t.x) < 1e50)].sum()); y = t.f[t.off]; n_t = turns(np.r_[0. if m.lo == -INF else y[0], y, 0. if m.hi == INF else y[-1]])      # at a shared end of two parts both count
    covered = sorted((l + min(g * b.lo, g * b.hi), l + max(g * b.lo, g * b.hi)) for w, b, l, g in m.parts()); gap, end = covered[0][0] > m.lo, covered[0][1]
    for a, b in covered[1:]: gap |= a > end; end = max(end, b)
    mn = 0. if gap or end < m.hi or INF in (m.hi, -m.lo) or any(q[3] == 0 for q in sides) else float(t.f.min())
    o = dict(domain=m.domain, L2=L2, BV=emin >= 0 and not wig, H1=H1, S=S, tame=all(b.tame for b in m.base), pstar='none' if p is None else p, pstar_attained=at, jumps=len(jumps),
             rough=[(x, sd, e, 'zero' if v == 0 else 'pole' if e < 0 else 'positive') for x, sd, e, v in sides if not any(b.zigzag and x == l for w, b, l, g in m.parts())], jump_list=[(x, h) for x, h in jumps],
             places=sorted({place(x) for x in [q[0] for q in jumps] + [q[0] for q in sides if q[2] < 1]}), beta=max(-emin, 0.) if emin < 0 else 0., turns=n_t, minf=mn, flat=min(flat, 1.) if flat > 1e-9 else 0.,
             f2=f2, J=J, Theta=Th, R=R, B=B, tail=('log', min(logs)) if logs else min(power) if power else ('between' if 'between' in tail else 'exponential' if 'exponential' in tail else 'lighter') if tail else None,
             ends=[float(m.beside(m.lo, 1)[0]) if m.lo > -INF else 0., float(m.beside(m.hi, -1)[0]) if m.hi < INF else 0.], sequence=False)
    if o['J'] == 0: o['flat'] = 1.
    ffg, fis = (t.I(t.f * t.g**2), t.I(t.fisher)) if H1 else (INF, INF)
    for w, b, l, g in m.parts():              # the pieces of an endless zigzag that the code leaves out: swings amp k^-r, widths q k^(-q-1)
        if b.zigzag:
            q, r, amp, K = b.zigzag; v = m.beside(l, 1 if g > 0 else -1)[0]; D, W = w * amp / abs(g), q * abs(g); last = (D / 2 * K**-r)**(1 / 3), (abs(g) * K**-q)**(1 / 3)      # the piece that closes the cut one
            far = lambda a: K**(1 - a) / (a - 1); j = D**(2 / 3) * W**(1 / 3) * far((2 * r + q + 1) / 3) - last[0]**2 * last[1]; o['J'] += v**(2 / 3) * j; o['Theta'] += v**(-1 / 3) * j
            o['B'] += v**(1 / 3) * (D**(1 / 3) * W**(2 / 3) * far((r + 2 * q + 2) / 3) - last[0] * last[1]**2); o['turns'] = INF
            if H1: z = D**2 / W * far(2 * r - q - 1); o['R'] += z; ffg += v * z; fis += z / v
    R, J = o['R'], o['J']
    o['F'] = None if J in (0., INF) else R**(1 / 3) / J if H1 else INF
    o['u'] = ffg / (R * f2) if H1 and J > 0 else None
    o['rho'] = (fis / R)**(1 / 3) if H1 and J > 0 and all(e > 1 for x, sd, e, v in sides if v == 0) else None
    return o


# ---------------------------------------------------------------- the rule that each `series` row of a problem has to satisfy
fin = lambda t: t['J'] not in (0., INF)
RULES = {
    'equal-vs-free': lambda t: t['H1'] and fin(t) and t['flat'] == 0,
    'onset': lambda t: t['H1'] and fin(t) and t['turns'] == 0 and t['F'] <= 1.1,
    'turns': lambda t: t['H1'] and fin(t),
    'hidden': lambda t: t['H1'] and fin(t),
    'equal-choice': lambda t: t['S'] and fin(t),
    'poles': lambda t: t['beta'] > 0 and t['L2'],
    'roughness': lambda t: t['L2'] and (t['J'] != 0 or t['jumps'] > 0),
    'jumps': lambda t: t['jumps'] > 0 and all(e >= 1 for _, _, e, _ in t['rough']),
    'flat': lambda t: t['flat'] > 0,
    'stationary': lambda t: t['H1'] and t['flat'] == 0 and any(e > 1 and z == 'positive' for _, _, e, z in t['rough']),
    'first-cut': lambda t: t['H1'],
    'few-cuts': lambda t: t['H1'] and t['minf'] > 0,
    'place': lambda t: t['jumps'] > 0 or t['beta'] > .25,
    'tails': lambda t: t['domain'] != 'I' and t['tame'] and t['tail'] is not None,
    'domain': lambda t: t['L2'],
    'trap': lambda t: True,
    'waves': lambda t: t['H1'] and fin(t) and t['flat'] == 0 and t['turns'] >= 2,
    'modes': lambda t: t['H1'] and t['turns'] >= 2,
    'natural': lambda t: t['L2'] and t['J'] != 0,
    'composite': lambda t: t['L2'] and t['J'] != 0,
    'unbounded': lambda t: t['domain'] != 'I' and t['L2'] and (t['H1'] or t['BV']),
}
