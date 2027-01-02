"""Checks of loss.py against closed forms, mpmath and cosine series. By an AI agent. No human has read this.

    python3 test_loss.py        # about 40 seconds. Prints the largest error and the time of each check, and stops with an error if one fails"""
import os, sys, time
import mpmath as mp
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from loss import Pieces, Function, histogram, loss, square, value
from parts import Density, Base, KINDS, bisect
mp.mp.dps = 60; M = mp.mpf; rng = np.random.default_rng(1); FAILED = []

KINDS['testlog'] = lambda: Base(lambda t: (1 - np.log(t)) / 2, lambda t: t - t * np.log(t) / 2, lambda u: bisect(lambda t: t - t * np.log(t) / 2, u, 0 * u, u), pts=[(0., 1, 0.), (1., -1, 1.)])


def check(name, got, exact, tol, f2=None):
    "got: (Loss, seconds). tol is relative to the loss, or to f2 if given. The error bound has to hold as well, up to rounding"
    r, t = got; exact = float(exact); d = abs(r.value - exact); ok = r.status == 'ok' and d <= tol * (f2 or exact) and d <= r.error + 1e-12 * exact + 1e-14 * (f2 or 0)
    print(f"{'ok  ' if ok else 'FAIL'} {name:62s} loss {exact:9.3g}  error / {'f2  ' if f2 else 'loss'} {d / (f2 or exact):7.1e}  bound / loss {r.error / exact:7.1e}  {t:6.2f} s"); FAILED.extend([] if ok else [name]); return ok


def status(name, got, want):
    r, t = got; ok = r.status.startswith(want) and (r.value == np.inf if want == 'infinite' else np.isnan(r.value)); print(f"{'ok  ' if ok else 'FAIL'} {name:62s} {r.status}  {t:.2f} s"); FAILED.extend([] if ok else [name])


def timed(*a, **k): t = time.time(); r = loss(*a, **k); return r, time.time() - t


# ---------------------------------------------------------------- pieces against closed forms: f = sum of c |x-s|^p on each of a few intervals
def closed(s, segments, edges, coef, lo=0, hi=1):
    "int (fhat - f)^2 in exact powers of x - s, and int f^2. segments: [(a, b, {p: c})] without overlap, each on one side of s"
    s = M(s); total = f2 = M(0); E = [M(float(e)) for e in edges]; L = [[M(float(v)) for v in mp.taylor(lambda z: mp.legendre(j, z), 0, j)] for j in range(4)]
    def I(D, a, b): u, v = sorted((abs(a - s), abs(b - s))); return sum(x * y * (v**(p + q + 1) - u**(p + q + 1)) / (p + q + 1) for p, x in D.items() for q, y in D.items())
    for a, b, D in segments:
        a, b = M(a), M(b); D = {M(p): M(c) for p, c in D.items()}; f2 += I(D, a, b); sg = 1 if b > s else -1
        if a < E[0]: total += I(D, a, min(b, E[0]))
        if b > E[-1]: total += I(D, max(a, E[-1]), b)
        for i in range(len(E) - 1):
            l, r = max(a, E[i]), min(b, E[i + 1])
            if l >= r: continue
            h = E[i + 1] - E[i]; z0, z1 = 2 * (s - E[i]) / h - 1, 2 * sg / h; G = {p: -c for p, c in D.items()}          # z = z0 + z1 |x-s|
            for j, c in enumerate(coef[i]):
                for k, v in enumerate(L[j]):
                    for q in range(k + 1): G[M(q)] = G.get(M(q), M(0)) + M(float(c)) * mp.sqrt((2 * j + 1) / h) * v * mp.binomial(k, q) * z0**(k - q) * z1**q
            total += I(G, l, r)
    return total, f2


def near(m, edges, degree, by=1e-4):
    "pieces close to f, so that the loss is small"
    P = Function(lambda c, d: value(m, c, d), [], 1, (0, 1)).pieces(edges, degree); P.coef *= 1 + by * rng.standard_normal(P.coef.shape); return P


def pole(b, w, s, sg, h): c = w * (1 - b) / b / h; return {-b: c * h**b, 0: -c}                  # the part 'pole' of weight w and scale h beside s


def powers():
    u = lambda b: (Density('I', [.4, 'uniform', {}], [.6, 'purepole', {'b': b}]), 0., [(0, 1, {0: .4, -b: .6 * (1 - b)})])
    def inside(b): a, c = pole(b, .35, .3, -1, .25), pole(b, .35, .3, 1, .5); a[0] += .3; c[0] += .3; return Density('I', [.3, 'uniform', {}], [.35, 'pole', {'b': b}, .3, .25, True], [.35, 'pole', {'b': b}, .3, .5]), .3, [(0, M(.3) - M(.25), {0: .3}), (M(.3) - M(.25), .3, a), (.3, M(.3) + M(.5), c), (M(.3) + M(.5), 1, {0: .3})]
    corner = Density('I', [1., 'lines', {'x': [0., .3, 1.], 'left': [.5, 2., .25]}]); A = .3 * 1.25 + .7 * 1.125; C = (corner, .3, [(0, .3, {0: 2 / A, 1: -1.5 / .3 / A}), (.3, 1, {0: 2 / A, 1: -1.75 / .7 / A})])
    for name, (m, s, seg) in (('corner', C), ('pole 0.1 at 0', u(.1)), ('pole 0.4 at 0', u(.4)), ('pole 0.45 at 0', u(.45)), ('pole 0.1 inside', inside(.1)), ('pole 0.4 inside', inside(.4))):
        for d in range(4):
            for kind, e in (('edge at s', np.array(sorted({0., .04, s, s + 1e-9, .31, .7, 1.}))), ('s in a piece', np.array([0., 1e-12, .01, .2, .299, .3003, .5, .9, .95]))):
                P = near(m, e, d, .01); exact, f2 = closed(s, seg, P.edges, P.coef); check(f'pieces, {name}, {kind}, degree {d}', timed(m, P), exact, 1e-14, float(f2))
                if not d:
                    old = m.loss(P.edges, P.coef[:, 0] / np.sqrt(P.h), float(f2)); assert abs(old - exact) < 1e-13 * f2
    m, s, seg = u(.4); e = np.r_[0, np.geomspace(1e-38, 1, 120)]; P = near(m, e, 3); z = Function(lambda c, d: value(m, c, d) * 1., [], 1, (0, 1)); x, f2 = closed(s, seg, P.edges, P.coef)
    check('pieces down to 1e-38 at a pole 0.4', timed(m, P), x, 1e-14, float(f2)); check('the same as a function', timed(m, P.function()), x, 1e-3)


def smooth():
    m = Density('I', [1., 'wave', {'k': 2, 'a': .5, 'phase': .1}]); f = lambda x: 1 - M(.5) * mp.cos(2 * mp.pi * (2 * x + M(.1))); f2 = 1.125
    for d in range(4):
        P = near(m, np.linspace(0, 1, 41), d, 0); E = [M(float(e)) for e in P.edges]; x = M(0)
        for i in range(len(E) - 1):
            h = E[i + 1] - E[i]; c = [M(float(c)) * mp.sqrt((2 * j + 1) / h) for j, c in enumerate(P.coef[i])]; z, w = map(lambda v: [M(float(t)) for t in v], np.polynomial.legendre.leggauss(16))
            x += sum(b * (sum(y * mp.legendre(j, a) for j, y in enumerate(c)) - f(E[i] + h * (a + 1) / 2))**2 for a, b in zip(z, w)) * h / 2
        check(f'pieces, smooth, degree {d}', timed(m, P, f2), x, 3e-15, f2); check(f'the same as a function, degree {d}', timed(m, P.function()), x, 1e-3)


def many():
    m = Density('I', [.3, 'uniform', {}], [.35, 'pole', {'b': .4}, .3, .25, True], [.35, 'pole', {'b': .4}, .3, .5]); f2 = square(m)
    for n in (1000, 10**6):
        e = np.unique(np.r_[0., rng.random(n - 1), 1.]); k = np.maximum(np.diff(e) * n, .5); H = rng.random(n) * 3; old = m.loss(e, H, f2); check(f'histogram with {n} random bins, against Density.loss', timed(m, histogram(e, H)), old, 1e-13, f2)
    P = near(m, e, 3, .01); r = timed(m, P); q = timed(m, P.function()); check('a million cubic pieces', r, q[0].value, 1e-3 if q[0].status == 'ok' else 0); print(f'     the same as a function {q[1]:.2f} s')


# ---------------------------------------------------------------- functions
def kernel(x, h):
    "Gaussian kernel with reflection at 0 and 1"
    X = np.concatenate([s * x + 2 * j for s in (1, -1) for j in (-2, -1, 0, 1, 2)]); X = np.sort(X[(X > -9 * h) & (X < 1 + 9 * h)]); k = lambda y: np.exp(-y * y / 2).sum(1) / (len(x) * h * np.sqrt(2 * np.pi))
    def f(c, d):
        y = c + d; o = np.argsort(y); r = np.empty(len(y))
        for j in np.array_split(o, max(1, len(o) // 200)): z = X[np.searchsorted(X, y[j[0]] - 9 * h):np.searchsorted(X, y[j[-1]] + 9 * h)]; r[j] = k((y[j][:, None] - z) / h)
        return r
    return Function(f, [], h, (0., 1.), 1.)


def kernels():
    wave, b = Density('I', [1., 'wave', {'k': 3, 'a': .5, 'phase': 0.}]), .4; spike = Density('I', [.5, 'uniform', {}], [.5, 'purepole', {'b': b}]); B = []
    for m, H in ((wave, (.3, .03, .003, 3e-4)), (spike, (.3, .03, .01))):
        x = m.sample(300, [5]); f2 = 1.125 if m is wave else float(.25 + .5 + .25 * M(1 - b)**2 / (1 - 2 * M(b)))
        for h in H:
            k = np.arange(1, int(9 / (np.pi * h)) + 3); c = np.array([np.cos(np.pi * j * x).mean() for j in k]) * np.exp(-(np.pi * k * h)**2 / 2) * np.sqrt(2); a = np.zeros(len(k))      # coefficients of sqrt 2 cos pi k x
            if m is wave: a[k == 6] = -.5 / np.sqrt(2)
            else:
                with mp.workdps(30): a = np.array([float(.5 * mp.sqrt(2) * mp.hyp1f2(M(1 - b) / 2, .5, 1 + M(1 - b) / 2, -(mp.pi * int(j) / 2)**2)) for j in k])
            F = kernel(x, h); check(f"kernel, h = {h}, {'smooth' if m is wave else 'pole 0.4'}", timed(m, F), f2 - 1 + np.sum(c * c - 2 * a * c), 1e-3)
            if h == .03: P = F.pieces(np.unique(np.r_[0, np.linspace(0, 1, 400)]), 7); check('   the same projected on pieces', timed(m, P), f2 - 1 + np.sum(c * c - 2 * a * c), 1e-9)


def poles():
    m = Density('I', [1., 'purepole', {'b': .4}]); sq = lambda a, b: M(1 - a) * M(1 - b) / (1 - M(a) - M(b)); P = lambda a: lambda c, d: (1 - a) * np.abs(c + d)**-a
    for a in (.3, .4001, .49, .499): check(f'fhat ~ x^-{a} on f ~ x^-0.4', timed(m, Function(P(a), [(0., 0., a)], 1., (0., 1.), 1.)), sq(a, a) - 2 * sq(a, .4) + sq(.4, .4), 1e-3)
    check('fhat ~ x^-0.49 on the uniform density', timed(Density('I', [1., 'uniform', {}]), Function(P(.49), [(0., 0., .49)], 1., (0., 1.), 1.)), sq(.49, .49) - 1, 1e-3)
    status('fhat ~ x^-0.5', timed(m, Function(P(.5), [(0., 0., .5)], 1., (0., 1.), 1.)), 'infinite')
    for a, say in ((.5, .3), (.6, 0.), (.5, 0.)): status(f'fhat ~ x^-{a}, but declared {say}', timed(m, Function(P(a), [(0., 0., say)], 1., (0., 1.), 1.)), 'failed')
    for gap in (1e-3, 1e-9, 1e-13):                # f has a corner at q, just beside the pole of fhat at s
        for a in (.2, .49):
            s, A = .3, M(a); q = s + gap; m = Density('I', [1., 'lines', {'x': [0., q, 1.], 'left': [1., 1.5, .5]}]); S, Q = M(s), M(q); Z = Q * 1.25 + 1 - Q; z = (S**(1 - A) + (1 - S)**(1 - A)) / (1 - A); I = lambda u, k: u**(k + 1 - A) / (k + 1 - A)
            line = lambda at, slope, sg, l, r: (I(r, 0) - I(l, 0)) * at + sg * slope * (I(r, 1) - I(l, 1))          # int |x-s|^-a (at + slope (x-s)) over l < |x-s| < r
            fg = (line(1 + S / Q / 2, 1 / Q / 2, -1, M(0), S) + line(1 + S / Q / 2, 1 / Q / 2, 1, M(0), Q - S) + line(M(1.5) + (Q - S) / (1 - Q), -1 / (1 - Q), 1, Q - S, 1 - S)) / Z / z; g2 = (S**(1 - 2 * A) + (1 - S)**(1 - 2 * A)) / (1 - 2 * A) / z**2; zz = float(z)
            check(f'fhat ~ |x-s|^-{a} inside, f has a corner at s + {gap:.0e}', timed(m, Function(lambda c, d: np.abs((c - s) + d)**-a / zz, [(s, a, a)], 1., (0., 1.), 1.)), square(m) - 2 * fg + g2, 1e-3)
    m = Density('I', [1., 'testlog', {}]); check('f = (1 + log 1/x) / 2, fhat the same times 1.01', timed(m, Function(lambda c, d: .505 * (1 - np.log(c + d)), [], 1., (0., 1.), 1.01)), 1.25e-4, 1e-3)
    e = np.r_[0, np.geomspace(1e-9, 1, 30)]; H = rng.random(30); check('   histogram', timed(m, histogram(e, H), 1.25), m.loss(e, H, 1.25), 1e-14, 1.25); assert abs(square(m) - 1.25) < 1e-13
    # f = .3 + .7 (pole 0.4 at s, both sides), fhat = |x-r|^-a / z with r = s + gap
    s, b, a = .3, .4, .35; m = Density('I', [.3, 'uniform', {}], [.35, 'pole', {'b': b}, s, .25, True], [.35, 'pole', {'b': b}, s, .5]); L, R, f2 = pole(b, .35, s, -1, .25), pole(b, .35, s, 1, .5), square(m)
    for gap in (0., 1e-15, 1e-9, 1e-3):
        r = float(s + gap); g = M(r) - M(s); z = (M(r)**(1 - M(a)) + (1 - M(r))**(1 - M(a))) / (1 - M(a)); A = M(a); prim = lambda u: mp.sign(u) * abs(u)**(1 - A) / (1 - A); flat = lambda l, h: prim(M(h) - M(r)) - prim(M(l) - M(r))      # int |x-r|^-a
        def cross(l, side):                      # int over the l beside s of |x-s|^-b |x-r|^-a
            if g == 0: return M(l)**(1 - M(b) - A) / (1 - M(b) - A)
            out = lambda w, e, q: w**(1 - q) * g**-e / (1 - q) * mp.hyp2f1(e, 1 - q, 2 - q, -w / g)          # int_0^w u^-q (u+g)^-e
            return out(M(l), A, M(b)) if side < 0 else g**(1 - M(b) - A) * mp.beta(1 - M(b), 1 - A) + out(M(l) - g, M(b), A)
        sl, sr = M(s) - M(.25), M(s) + M(.5); fg = (M(.3) * z + M(L[-b]) * cross(.25, -1) + M(L[0]) * flat(sl, s) + M(R[-b]) * cross(.5, 1) + M(R[0]) * flat(s, sr)) / z
        g2 = (M(r)**(1 - 2 * A) + (1 - M(r))**(1 - 2 * A)) / (1 - 2 * A) / z**2; zz = float(z)
        check(f'fhat ~ |x-r|^-0.35 inside, r = s + {r - s:.1e}, f ~ |x-s|^-0.4', timed(m, Function(lambda c, d: np.abs((c - r) + d)**-a / zz, [(r, a, a)], 1., (0., 1.), 1.)), f2 + g2 - 2 * fg, 1e-3)


def spikes():
    m = Density('I', [1., 'wave', {'k': 1, 'a': .5, 'phase': 0.}]); x0, v, w = .37, 1e-10, 2 * np.pi
    for n in (1e3, 1e6):                         # fhat = (1 - 1/n) (1 - 0.4 cos 2 pi x) + a normal spike
        f = lambda c, d: (1 - 1 / n) * (1 - .4 * np.cos(w * (c + d))) + np.exp(-(((c - x0) + d) / v)**2 / 2) / (n * v * np.sqrt(w)); D = -1 / n, -(1 - 1 / n) * .4 + .5; exact = D[0]**2 + D[1]**2 / 2 + 1 / (n * n * v * 2 * np.sqrt(np.pi)) + 2 / n * (D[0] + D[1] * np.cos(w * x0))
        check(f'spike of mass {1 / n:.0e} and width 1e-10', timed(m, Function(f, [(x0, 0., 0.)], lambda x: np.maximum(v, np.minimum(abs(x - x0) / 4, .1)), (0., 1.), 1.)), exact, 1e-3)
        status('   the same, but the spike is not declared', timed(m, Function(f, [], .1, (0., 1.), 1.)), 'failed')
    status('wrong mass', timed(m, Function(lambda c, d: 1.00001 + 0 * c, [], 1., (0., 1.), 1.)), 'failed')
    status('no mass known, and fhat is not a number', timed(m, Function(lambda c, d: np.nan * c, [], 1., (0., 1.))), 'failed'); status('a width that needs too many cells', timed(m, Function(f, [], 1e-9, (0., 1.))), 'failed')


def tails():
    phi = lambda c, d: np.exp(-(c + d)**2 / 2) / np.sqrt(2 * np.pi)
    for v in (1., 1.5, 2.):
        m = Density('R', [1., 'student', {'v': v}]); V = M(v); c = mp.gamma((V + 1) / 2) / mp.gamma(V / 2) / mp.sqrt(V * mp.pi); f2 = c * c * mp.sqrt(V) * mp.beta(.5, V + .5); f = lambda x: c * (1 + x * x / V)**(-(V + 1) / 2)
        with mp.workdps(25): x = f2 + 1 / (2 * mp.sqrt(mp.pi)) - 2 * mp.quad(lambda t: f(t) * mp.npdf(t), np.linspace(-12, 12, 13).tolist())
        check(f'Student {v}, fhat normal, cut at 12', timed(m, Function(phi, [], 1., (-12., 12.), 1.)), x, 1e-3); check('   infinite support', timed(m, Function(phi, [(0., 0., 0.)], 1., (-np.inf, np.inf), 1.)), x, 1e-3)
        e = np.r_[-1e6, -50, np.linspace(-6, 6, 25), 50, 1e6]; H = np.diff(m.cdf(e)) / np.diff(e); check('   histogram from -1e6 to 1e6', timed(m, histogram(e, H)), m.loss(e, H, float(f2)), 1e-13, float(f2))
        P = Function(lambda c, d: value(m, c, d), [], 1., (-50., 50.)).pieces(e[1:-1], 3); P.coef *= 1.01
        with mp.workdps(20): x = 2 * mp.quad(lambda t: f(t)**2, [50, 200, 1e3, 1e4, 1e6, mp.inf]) + sum(mp.quad(lambda t: (M(float(P.f(np.array([float(a)]), np.array([float(t - M(float(a)))]))[0])) - f(t))**2, [M(float(a)), (M(float(a)) + M(float(b))) / 2, M(float(b))], maxdegree=5) for a, b in zip(e[1:-2], e[2:-1])) if v == 1.5 else None
        if x: check('   cubic pieces on [-50, 50]', timed(m, P), x, 1e-12, float(f2)); check('   the same as a function', timed(m, P.function()), x, 1e-3)
    m = Density('R', [1., 'student', {'v': 1.}]); X = m.sample(50, [3]); h = .3; K = lambda a, x: a / (np.pi * (a * a + x * x)); F = lambda c, d: K(h, (c + d)[:, None] - X).mean(1)
    check('Cauchy kernel on Cauchy, infinite support', timed(m, Function(F, [(x, 0., 0.) for x in X], lambda x: np.maximum(h, np.abs(np.subtract.outer(x, X)).min(1)), (-np.inf, np.inf), 1.)), K(2, 0) + K(2 * h, np.subtract.outer(X, X)).mean() - 2 * K(1 + h, X).mean(), 1e-3)
    m = Density('H', [1., 'lomax', {'a': 1.2}]); f2 = 1.2**2 / 3.4; fg = 1.2 * mp.e * mp.expint(2.2, 1)
    check('Lomax 1.2 on the half-line, fhat exponential, cut at 40', timed(m, Function(lambda c, d: np.exp(-(c + d)), [], 1., (0., 40.), 1.)), f2 + .5 - 2 * fg, 1e-3); check('   infinite support', timed(m, Function(lambda c, d: np.exp(-(c + d)), [(0., 0., 0.)], 1., (0., np.inf), 1.)), f2 + .5 - 2 * fg, 1e-3)
    m = Density('H', [1., 'logtail', {'p': 2.}]); e = np.r_[0, np.geomspace(1, 1e200, 60)]; H = np.diff(m.cdf(e)) / np.diff(e); check('log tail, histogram up to 1e200', timed(m, histogram(e, H)), m.loss(e, H, square(m)), 1e-12, square(m))
    m = Density('I', [1., 'uniform', {}]); r, t = timed(m, Function(lambda c, d: np.where(c + d < 0, .25, .75), [(0., 0., 0.)], 1., (-1., 1.), 1.)); check('fhat with mass outside the domain', (r, t), .0625, 1e-3); check('the same pieces', timed(m, Pieces([-1., 0., 1.], [.25, .75])), .0625, 1e-12)


def new():
    "the densities of version 2: a histogram against the exact loss of parts.py, and cubic pieces against the same as a function"
    import bench
    for i in bench.read('v2/catalogue.json'):
        m = bench.density(i); f2 = square(m); e = np.linspace(0, 1, 38) if m.domain == 'I' else np.linspace(-.1, 1.2, 41); H = np.diff(m.cdf(e)) / np.diff(e) * 1.05; check(f'{i}, histogram', timed(m, histogram(e, H)), m.loss(e, H, f2), 1e-9, f2)
        P = near(m, np.linspace(0, 1, 9) if m.domain == 'I' else np.linspace(-.1, 1.2, 9), 3, .05) if i.split('-')[0] not in ('log', 'look', 'terms', 'poledomain') and not i.startswith('drawn') else Pieces(np.linspace(0, 1, 6), rng.standard_normal((5, 4)))
        r = loss(m, P); check('   cubic pieces against the same as a function', timed(m, P.function()), r.value, 1e-3 * r.value / f2, f2)


if __name__ == '__main__':
    t = time.time()
    for part in (powers, smooth, many, kernels, poles, spikes, tails, new): s = time.time(); part(); print(f'---- {part.__name__}: {time.time() - s:.1f} s')
    print(f'{time.time() - t:.0f} s,', 'FAILED: ' + '; '.join(FAILED) if FAILED else 'all checks passed'); sys.exit(bool(FAILED))
