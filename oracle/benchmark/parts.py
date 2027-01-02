"""Parts with closed forms, and densities that are mixtures of moved and rescaled parts.

A density is data: a domain and a list of [weight, kind, params, loc, scale, flip]. So it can be stored as JSON.

Each kind of part is a density of t on [lo, hi] in its own units, and x = loc + scale t (or loc - scale t if flip).
It lists its special points as (t0, side, e). On that side of t0 the part behaves like (value) + c |t-t0|^e.
An end of the support has to be listed. Points with e < 1 must be at t0 = 0, where t keeps all its digits."""
import numpy as np
from scipy import special as sp

INF = np.inf
KINDS = {}
DOMAINS = {'I': (0., 1.), 'H': (0., INF), 'R': (-INF, INF)}


def bisect(F, u, a, b, it=80):
    a, b = np.broadcast_to(a, u.shape).astype(float), np.broadcast_to(b, u.shape).astype(float)
    for _ in range(it):
        m = (a + b) / 2; up = F(m) < u; a = np.where(up, m, a); b = np.where(up, b, m)
    return (a + b) / 2


class Base:
    "a kind of part with its parameters fixed, in its own units"
    def __init__(s, pdf, cdf, ppf, lo=0., hi=1., pts=(), mesh=(), tail=None, tame=True, pstar=None, lim=None, zigzag=None):
        s._pdf, s._cdf, s._ppf, s.lo, s.hi, s.pts, s.mesh = pdf, cdf, ppf, lo, hi, list(pts), list(mesh)
        s.tail, s.tame, s.pstar, s._lim, s.zigzag = tail, tame, pstar, lim, zigzag
    def pdf(s, t):
        t = np.asarray(t); r = t.real if np.iscomplexobj(t) else t
        ok = (r >= s.lo) & (r <= s.hi); out = np.zeros(t.shape, t.dtype if np.iscomplexobj(t) else float)
        with np.errstate(all='ignore'): out[ok] = s._pdf(t[ok])
        return out
    def fd(s, t):
        "density and derivative, by a complex step"
        t = np.asarray(t, float); h = 1e-40 * np.maximum(np.abs(t), 1e-260); 
        return s.pdf(t), s.pdf(t + 1j * h).imag / h
    def cdf(s, t):
        t = np.asarray(t, float)
        with np.errstate(all='ignore'):
            return np.where(t <= s.lo, 0., np.where(t >= s.hi, 1., s._cdf(np.clip(t, s.lo, s.hi))))
    def ppf(s, u):
        with np.errstate(all='ignore'): return s._ppf(np.asarray(u, float))
    def lim(s, t0, side):
        "value, slope and exponent just beside t0. The exponent is None if t0 is not special"
        if (side > 0 and not s.lo <= t0 < s.hi) or (side < 0 and not s.lo < t0 <= s.hi): return 0., 0., None
        e = next((q[2] for q in s.pts if q[0] == t0 and q[1] == side), None)
        if s._lim: return (*s._lim(t0, side), e)
        with np.errstate(all='ignore'): return float(s.pdf(np.array([t0]))[0]), float(s.fd(np.array([t0 + side * 1e-200]))[1][0]), e


def kind(fn):
    KINDS[fn.__name__] = fn
    return fn


# ---------------------------------------------------------------- on a bounded interval
@kind
def lines(x, left, right=None, _tame=True, _pstar=None):
    "piecewise linear. On [x_i, x_(i+1)] from left_i to right_i. Without `right`, `left` has the values at all x"
    x, left = np.asarray(x, float), np.asarray(left, float)
    if right is None: left, right = left[:-1], left[1:]
    right = np.asarray(right, float); h = np.diff(x); A = (h * (left + right) / 2).sum(); l, r = left / A, right / A
    sl = (r - l) / h; F = np.r_[0., np.cumsum(h * (l + r) / 2)]; m = len(h)
    at = lambda t: np.clip(np.searchsorted(x, t.real if np.iscomplexobj(t) else t, side='right') - 1, 0, m - 1)
    def pdf(t): i = at(t); return l[i] + sl[i] * (t - x[i])
    def cdf(t): i = at(t); z = t - x[i]; return F[i] + z * (l[i] + sl[i] * z / 2)
    def ppf(u):
        i = np.clip(np.searchsorted(F, u, side='right') - 1, 0, m - 1); v = np.maximum(u - F[i], 0)
        return x[i] + np.minimum(2 * v / (l[i] + np.sqrt(np.maximum(l[i]**2 + 2 * sl[i] * v, 0)) + 1e-300), h[i])
    def lim(t0, side):
        i = np.searchsorted(x, t0, side='right') - 1 if side > 0 else np.searchsorted(x, t0, side='left') - 1
        return float(l[i] + sl[i] * (t0 - x[i])), float(sl[i])
    pts = [(t, sd, 1.) for t in x for sd in (1, -1) if not (t == x[0] and sd < 0) and not (t == x[-1] and sd > 0)] if _pstar is None else [(x[0], 1, 1.), (x[-1], -1, 1.)]
    return Base(pdf, cdf, ppf, x[0], x[-1], pts, x, tame=_tame, pstar=_pstar, lim=lim)
@kind
def uniform(): return lines([0., 1.], [1., 1.])
@kind
def steps(x, y): return lines(x, y, y)
@kind
def zigzag(q, r, amp=.8, K=2000):
    """up and down between the places k^-q, with swings k^-r: like 1 + x^b sin x^-a with a = 1/q and b = r/q.
    The endless one has p* = q/(q+1-r), and a finite J for 1 - r < q/2. The code cuts it at k = K"""
    k = np.arange(K, 0, -1.); o = lines(np.r_[0., k**-q], 1 + amp / 2 * np.r_[0., (-1)**k * k**-r], None, False, q / (q + 1 - r) if r < q + 1 else INF)
    o.zigzag = (q, r, amp * o._pdf(np.array([0.]))[0], K); return o
@kind
def power(e):
    "(1+e) t^e, e > 0. It jumps to zero at t = 1"
    return Base(lambda t: (1 + e) * t**e, lambda t: t**(1 + e), lambda u: u**(1 / (1 + e)), pts=[(0., 1, e), (1., -1, 1.)])
@kind
def purepole(b):
    "(1-b) t^-b. It jumps to zero at t = 1, so use it on all of [0,1] only"
    return Base(lambda t: (1 - b) * t**-b, lambda t: t**(1 - b), lambda u: u**(1 / (1 - b)), pts=[(0., 1, -b), (1., -1, 1.)])
@kind
def pole(b):
    "proportional to t^-b - 1: a pole that ends without a jump"
    c = (1 - b) / b; G = lambda s: (s - (1 - b) * s**(1 / (1 - b))) / b          # s = t^(1-b)
    return Base(lambda t: c * (t**-b - 1), lambda t: G(t**(1 - b)), lambda u: bisect(G, u, b * u, u)**(1 / (1 - b)), pts=[(0., 1, -b), (1., -1, 1.)])
@kind
def cusp(e):
    "proportional to 1 - t^e: one side of a cusp that points up"
    c = (1 + e) / e; F = lambda t: c * (t - t**(1 + e) / (1 + e))
    return Base(lambda t: c * (1 - t**e), F, lambda u: bisect(F, u, u / c, u), pts=[(0., 1, e), (1., -1, 1.)])
@kind
def bump():
    "(1 + cos pi t)/2 on [-1,1]. Value and slope vanish at the ends"
    F = lambda t: (1 + t + np.sin(np.pi * t) / np.pi) / 2
    return Base(lambda t: (1 + np.cos(np.pi * t)) / 2, F, lambda u: bisect(F, u, -1., 1.), -1., 1., [(-1., 1, 2.), (1., -1, 2.)], [0.])
@kind
def wave(k, a, phase=0.):
    "1 - a cos(2 pi (k t + phase)) on [0,1], k a whole number"
    w = 2 * np.pi; s0 = np.sin(w * phase); F = lambda t: t - a * (np.sin(w * (k * t + phase)) - s0) / (w * k)
    return Base(lambda t: 1 - a * np.cos(w * (k * t + phase)), F, lambda u: bisect(F, u, np.maximum(u - a / k, 0), np.minimum(u + a / k, 1)),
                pts=[(0., 1, 2.), (1., -1, 2.)] + [((j - phase) / k, sd, 2.) for j in range(k + 2) for sd in (-1, 1) if a == 1 and 1e-9 < (j - phase) / k < 1 - 1e-9], mesh=np.linspace(0, 1, 4 * k + 1))
@kind
def expcut(r):
    "proportional to exp(-r t) on [0,1]"
    c = r / -np.expm1(-r)
    return Base(lambda t: c * np.exp(-r * t), lambda t: np.expm1(-r * t) / np.expm1(-r), lambda u: -np.log1p(u * np.expm1(-r)) / r,
                pts=[(0., 1, 1.), (1., -1, 1.)], mesh=[v / r for v in (1, 4, 10, 30) if v < r])
@kind
def normcut(m, s):
    "the normal density with mean m and standard deviation s, cut to [0,1]"
    a, b = sp.ndtr([-m / s, (1 - m) / s]); c = 1 / (b - a) / s / np.sqrt(2 * np.pi)
    return Base(lambda t: c * np.exp(-((t - m) / s)**2 / 2), lambda t: (sp.ndtr((t - m) / s) - a) / (b - a), lambda u: np.clip(m + s * sp.ndtri(a + u * (b - a)), 0, 1),
                pts=[(0., 1, 1.), (1., -1, 1.)], mesh=[t for t in m + s * np.array([-8, -4, -2, 0, 2, 4, 8]) if 0 < t < 1])
@kind
def rise(c, s):
    "a smooth step up at c, of width s: proportional to 1/(1 + exp(-(t-c)/s)) on [0,1]"
    Q = lambda t: s * np.logaddexp(0, (t - c) / s); z0 = Q(0.); Z = Q(1.) - z0
    def pdf(t):
        z = (t - c) / s
        return (1 / (1 + np.exp(np.clip(-z.real, -700, 700) - 1j * z.imag)) if np.iscomplexobj(z) else 1 / (1 + np.exp(np.clip(-z, -700, 700)))) / Z
    F = lambda t: (Q(t) - z0) / Z
    return Base(pdf, F, lambda u: bisect(F, u, 0., 1.), pts=[(0., 1, 1.), (1., -1, 1.)],
                mesh=[t for t in c + s * np.array([-30, -10, -4, -1, 0, 1, 4, 10, 30]) if 0 < t < 1])
@kind
def bend(c, d, m, slope, shape):
    """on [0,1], f' has size `slope` min(1,|t-c|/d)^(m-1), so f - f(c) is like |t-c|^m. shape 'inflection', 'peak' or 'valley'"""
    r = m - 1.
    def g(a): return np.where(a.real < d, d / (r + 1) * (a / d)**(r + 1), d / (r + 1) + a - d)
    def G(a): return np.where(a < d, d * d / ((r + 1) * (r + 2)) * (a / d)**(r + 2), d * d / ((r + 1) * (r + 2)) + d / (r + 1) * (a - d) + (a - d)**2 / 2)
    sg = lambda t: np.where(t.real < 0, -1., 1.)
    if shape == 'inflection': S, I = lambda t: slope * sg(t) * g(sg(t) * t), lambda t: slope * G(np.abs(t))
    else:
        z = slope if shape == 'valley' else -slope; S, I = lambda t: z * g(sg(t) * t), lambda t: z * sg(t) * G(np.abs(t))
    i0 = I(np.array(-c)); k = 1 - float(I(np.array(1 - c)) - i0); F = lambda t: k * t + I(t - c) - i0
    o = Base(lambda t: k + S(t - c), F, lambda u: bisect(F, u, 0., 1.), pts=[(0., 1, 1.), (1., -1, 1.), (c, 1, m), (c, -1, m)], mesh=[c - d, c, c + d])
    if min(o._pdf(np.array([0., c, 1.]))) < 0 or not 0 < c - d < c + d < 1: raise ValueError('bend: negative density or too wide')
    return o
@kind
def beta(a, b):
    "the beta density, a > 0, b >= 1"
    c = np.exp(-sp.betaln(a, b)); pts = [(0., 1, a - 1 if a != 1 else 1.), (1., -1, b - 1 if b != 1 else 1.)]
    return Base(lambda t: c * t**(a - 1) * (1 - t)**(b - 1), lambda t: sp.betainc(a, b, t), lambda u: sp.betaincinv(a, b, u), pts=pts)
@kind
def ripple(b, a, c, r, k):
    """the line 1 + b (t-1/2) on [0,1] plus a local ripple a sin(pi k s) cos(pi s/2)^2 with s = (t-c)/r in [-1,1], k a whole number.
    The ripple has 2k bends of width r/k, adds no mass, and leaves f' continuous"""
    q = np.pi; w = [(k, .5), (k + 1, .25)] + [(k - 1, .25)] * (k > 1); S = lambda t: np.where(np.abs(t.real - c) < r, (t - c) / r, 1.)
    G = lambda s: sum(v * (np.cos(q * j) - np.cos(q * j * s)) / (q * j) for j, v in w)
    F = lambda t: t + b * t * (t - 1) / 2 + a * r * G(S(t)); pdf = lambda t: 1 + b * (t - .5) + a * sum(v * np.sin(q * j * S(t)) for j, v in w) * (np.abs(t.real - c) < r)
    o = Base(pdf, F, lambda u: bisect(F, u, 0., 1.), pts=[(0., 1, 1.), (1., -1, 1.)], mesh=np.linspace(c - r, c + r, 4 * k + 1))
    if not 0 < c - r < c + r < 1 or min(1 - abs(b) / 2, o._pdf(np.linspace(c - r, c + r, 400 * k)).min()) < 0: raise ValueError('ripple: negative density or too wide')
    return o


# ---------------------------------------------------------------- on the half-line
def zero(e): return [(0., 1, e if e != 0 else 1.)]
@kind
def gamma(a):
    c = np.exp(-sp.gammaln(a))
    pdf = (lambda t: c * np.exp(-t) * t**(a - 1)) if a < 20 else lambda t: np.where(t == 0, 0, np.exp((a - 1) * np.log(np.where(t == 0, 1, t)) - t - sp.gammaln(a)))
    return Base(pdf, lambda t: sp.gammainc(a, t), lambda u: sp.gammaincinv(a, u), 0., INF, zero(a - 1), tail='exponential')
@kind
def weibull(k):
    return Base(lambda t: k * t**(k - 1) * np.exp(-t**k), lambda t: -np.expm1(-t**k), lambda u: (-np.log1p(-u))**(1 / k), 0., INF, zero(k - 1),
                tail='exponential' if k == 1 else 'lighter' if k > 1 else 'between')
@kind
def halfnormal():
    return Base(lambda t: np.sqrt(2 / np.pi) * np.exp(-t * t / 2), lambda t: sp.erf(t / np.sqrt(2)), lambda u: np.sqrt(2) * sp.erfinv(u), 0., INF, [(0., 1, 2.)], tail='lighter')
@kind
def lognormal(s):
    return Base(lambda t: np.exp(-(np.log(t) / s)**2 / 2) / (t * s * np.sqrt(2 * np.pi)), lambda t: sp.ndtr(np.log(t) / s), lambda u: np.exp(s * sp.ndtri(u)),
                1e-300, INF, [(1e-300, 1, 2.)], tail='between')
@kind
def lomax(a):
    return Base(lambda t: a * (1 + t)**(-a - 1), lambda t: -np.expm1(-a * np.log1p(t)), lambda u: np.expm1(-np.log1p(-u) / a), 0., INF, [(0., 1, 1.)], tail=float(a))
@kind
def loglogistic(c):
    return Base(lambda t: c * t**(c - 1) / (1 + t**c)**2, lambda t: 1 / (1 + t**-c), lambda u: (u / (1 - u))**(1 / c), 0., INF, zero(c - 1), tail=float(c))
@kind
def logtail(p):
    "(p-1)/(y log^p y) with y = t + e, p > 1. Heavier than every power. Quantiles beyond exp(700) are cut there"
    L = lambda t: np.log(t + np.e)
    return Base(lambda t: (p - 1) / ((t + np.e) * L(t)**p), lambda t: -np.expm1((1 - p) * np.log(L(t))), lambda u: np.exp(np.minimum(np.exp(-np.log1p(-u) / (p - 1)), 700)) - np.e,
                0., INF, [(0., 1, 1.)], np.exp([2., 4, 8, *range(16, 353, 16)]), tail=('log', float(p)))
@kind
def folded(c):
    "the absolute value of a normal variable with mean c and standard deviation 1. Its slope at 0 is zero"
    k = 1 / np.sqrt(2 * np.pi); F = lambda t: sp.ndtr(t - c) - sp.ndtr(-t - c)
    return Base(lambda t: k * (np.exp(-(t - c)**2 / 2) + np.exp(-(t + c)**2 / 2)), F, lambda u: bisect(F, u, 0., c + 40.), 0., INF, [(0., 1, 2.)], mesh=[c] if c > 0 else [], tail='lighter')


# ---------------------------------------------------------------- on the line
@kind
def normal(): return Base(lambda t: np.exp(-t * t / 2) / np.sqrt(2 * np.pi), sp.ndtr, sp.ndtri, -INF, INF, tail='lighter')
@kind
def student(v):
    c = np.exp(sp.gammaln((v + 1) / 2) - sp.gammaln(v / 2)) / np.sqrt(v * np.pi)
    return Base(lambda t: c * np.exp(-(v + 1) / 2 * np.log1p(t * t / v)), lambda t: sp.stdtr(v, t), lambda u: sp.stdtrit(v, u), -INF, INF, tail=float(v))
@kind
def logistic():
    def pdf(t): a = np.where(t.real < 0, 1., -1.) * t; return np.exp(a) / (1 + np.exp(a))**2
    return Base(pdf, sp.expit, sp.logit, -INF, INF, tail='exponential')
@kind
def subbotin(a):
    "proportional to exp(-|t|^a). a = 1 is the Laplace density, a = 2 the normal one"
    c = a / (2 * sp.gamma(1 / a)); ab = lambda t: np.where(t.real < 0, -1., 1.) * t; i = 1 / a
    return Base(lambda t: c * np.exp(-ab(t)**a), lambda t: .5 + np.sign(t) * sp.gammainc(i, np.abs(t)**a) / 2, lambda u: np.sign(u - .5) * sp.gammaincinv(i, np.abs(2 * u - 1))**i,
                -INF, INF, [(0., 1, float(a)), (0., -1, float(a))], tail='exponential' if a == 1 else 'lighter' if a > 1 else 'between')


class Density:
    """Density('I', [weight, kind, params, loc, scale, flip], ...). loc, scale and flip may be left out (0, 1, False).
    Weights are normalized. The domain is 'I' = [0,1], 'H' = [0,inf) or 'R'. It is the domain a rule is told."""
    def __init__(s, domain, *parts):
        s.domain = domain; s.lo, s.hi = DOMAINS[domain]; s.spec = [list(p) + [0., 1., False][len(p) - 3:] for p in parts]
        W = sum(p[0] for p in parts); s.w = [p[0] / W for p in s.spec]
        s.base = [KINDS[p[1]](**p[2]) for p in s.spec]; s.loc = [float(p[3]) for p in s.spec]; s.g = [-float(p[4]) if p[5] else float(p[4]) for p in s.spec]
        for b, l, g in zip(s.base, s.loc, s.g):
            a = sorted((l + g * b.lo, l + g * b.hi))
            if a[0] < s.lo - 1e-12 or a[1] > s.hi + 1e-12: raise ValueError(f'a part lives on {a}, outside the domain {domain}')
    def parts(s): return zip(s.w, s.base, s.loc, s.g)
    def json(s): return dict(domain=s.domain, parts=s.spec)
    def at(s, c, d):
        "f and f' at x = c + d, where d may be far below the last digit of c"
        c, d = np.broadcast_arrays(np.asarray(c, float), np.asarray(d, float)); f = h = z = 0.
        for w, b, l, g in s.parts():
            a, k = b.fd((c - l) / g + d / g); f = f + w * a / abs(g); k = w * k / (abs(g) * g); h = h + k; z = z + np.abs(k)
        return f, np.where(np.abs(h) < 1e-13 * z, 0., h)
    def pdf(s, x): return sum(w * b.pdf((np.asarray(x, float) - l) / g) / abs(g) for w, b, l, g in s.parts())
    def dpdf(s, x): return s.at(x, 0.)[1]
    def cdf(s, x):
        x = np.asarray(x, float); return sum(w * (b.cdf((x - l) / g) if g > 0 else 1 - b.cdf((x - l) / g)) for w, b, l, g in s.parts())
    def quantiles(s, u): return np.concatenate([l + g * b.ppf(u) for w, b, l, g in s.parts()])
    def special(s):
        "the special points of all parts, in x"
        v = {float(x) for x in DOMAINS['I' if s.domain == 'I' else s.domain] if np.isfinite(x)}
        for w, b, l, g in s.parts(): v |= {float(l + g * q[0]) for q in b.pts}
        v = sorted(v); return [x for i, x in enumerate(v) if i == 0 or x - v[i - 1] > 1e-13 * max(1, abs(x))]
    def beside(s, x0, side):
        "value, slope and least special exponent of f just beside x0"
        v = k = 0.; E = []
        for w, b, l, g in s.parts():
            t = (x0 - l) / g; t = next((q[0] for q in b.pts if abs(l + g * q[0] - x0) <= 1e-13 * max(1, abs(x0))), t)
            a, h, e = b.lim(t, side if g > 0 else -side); v += w * a / abs(g); k += w * h / (abs(g) * g)
            if e is not None: E.append(e)
        return v, k, E
    def sample(s, n, seed):
        """the same on every machine: raw words of PCG64, one for the part and one for the quantile. seed is a list of integers"""
        r = np.random.PCG64(np.random.SeedSequence(seed)).random_raw(2 * n); u = ((r >> np.uint64(11)).astype(float) + .5) * 2.**-53
        k = np.minimum(np.searchsorted(np.cumsum(s.w), u[:n], side='right'), len(s.w) - 1); x = np.empty(n)
        for i, (w, b, l, g) in enumerate(s.parts()): x[k == i] = l + g * b.ppf(u[n:][k == i])
        return np.clip(x, s.lo, s.hi)
    def loss(s, edges, heights, f2):
        "integrated squared error of the histogram with these heights on the bins between `edges`, and 0 elsewhere. f2 is the integral of f^2"
        p = np.diff(s.cdf(edges)); return f2 + np.sum(heights**2 * np.diff(edges) - 2 * heights * p)
