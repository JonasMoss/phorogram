"""The taut string on the line. Numerical checks of notes/taut-string-line.md. One core.
Run from the repository root:
  python3 oracle/sim/tautstring-line/line.py risk    # about a minute, writes risk.csv
  python3 oracle/sim/tautstring-line/line.py check   # about a minute, tests the inequalities of the proof
Ties: 'data' S=0 at the first and S=1 at the last observation, 'zero' S=0 at x=0 and S=1 at the last
observation, 'wall' S=eps at the first and S=1-eps at the last observation. In the note these are D, Z and W.
The names of the checks are those of notes/taut-string-limit.md. In taut-string-line.md Lemma 2 is Lemma 3 and
Lemma 3 is Lemma 5."""
import ctypes, os, subprocess, sys, tempfile
import numpy as np
from scipy import integrate, special

here = os.path.dirname(os.path.abspath(__file__))
tmp = tempfile.mkdtemp()
so = os.path.join(tmp, "s.so")
subprocess.check_call(["gcc", "-O2", "-shared", "-fPIC", "-o", so,
                       os.path.join(here, "../tautstring/string01.c"), "-lm"])
lib = ctypes.CDLL(so)

def string(x, eps, tie):
    """Ends of the bins, slopes, heights, walls at the ends (1 upper, -1 lower, 0 tied), counts. x is sorted."""
    n = len(x); i = np.arange(1, n+1)
    lo, up, t = i/n-eps, (i-1)/n+eps, x
    if tie == "zero":
        t, lo, up = np.r_[0., x], np.r_[0., lo], np.r_[0., up]
    elif tie == "data":
        lo[0] = up[0] = 0.
    else:
        lo[0] = up[0] = eps
    lo[-1] = up[-1] = 1-eps if tie == "wall" else 1.
    t, lo, up = (np.ascontiguousarray(a, dtype=float) for a in (t, lo, up)); m = len(t)
    K, side, Y, k = np.zeros(m, np.int32), np.zeros(m, np.int32), np.zeros(m), ctypes.c_int()
    P = lambda a, c: a.ctypes.data_as(ctypes.POINTER(c))
    lib.string01(ctypes.byref(ctypes.c_int(m)), P(t, ctypes.c_double), P(lo, ctypes.c_double), P(up, ctypes.c_double),
                 P(K, ctypes.c_int), P(Y, ctypes.c_double), P(side, ctypes.c_int), ctypes.byref(k))
    K, Y, side = K[:k.value], Y[:k.value], side[:k.value].copy()
    if tie == "wall": side[0], side[-1] = 1, -1
    w = np.diff(t[K]); mass = np.diff(Y)-eps*np.diff(side)
    return t[K], np.diff(Y)/w, mass/w, side, mass*n

class Law:
    def __init__(s, f, df, cdf, ppf, norm2, J, half=False):
        s.f, s.df, s.cdf, s.ppf, s.norm2, s.J, s.half = f, df, cdf, ppf, norm2, J, half

q = lambda g, a, b: integrate.quad(g, a, b, limit=500, epsabs=1e-12)[0]
phi = lambda x: np.exp(-x*x/2)/np.sqrt(2*np.pi)
kap = 5.                                       # tails |x|^(-1-1/kap) = |x|^(-1.2)
dlog = lambda y: 1/(4*np.cosh(y/2)**2)
hf = lambda x: dlog(np.arcsinh(x)/kap)/(kap*np.sqrt(1+x*x))
def hdf(x):
    r = np.sqrt(1+x*x); y = np.arcsinh(x)/kap
    return -hf(x)*(np.tanh(y/2)/(kap*r)+x/r**2)
laws = {
 "normal": Law(phi, lambda x: -x*phi(x), special.ndtr, special.ndtri, 1/(2*np.sqrt(np.pi)),
               2*q(lambda x: (x*phi(x)**2)**(2/3), 0, 12)),
 "tails |x|^-1.2": Law(hf, hdf, lambda x: special.expit(np.arcsinh(x)/kap), lambda u: np.sinh(kap*special.logit(u)),
               2*q(lambda y: hf(np.sinh(y))**2*np.cosh(y), 0, 40),
               2*q(lambda y: (hf(np.sinh(y))*abs(hdf(np.sinh(y))))**(2/3)*np.cosh(y), 0, 60)),
 "exponential": Law(lambda x: np.exp(-x)*(x >= 0), None, lambda x: -np.expm1(-x), lambda u: -np.log1p(-u), .5, .75, True),
 "semicircle": Law(lambda x: 2/np.pi*np.sqrt(np.maximum(1-x*x, 0)), None,
               lambda x: .5+(x*np.sqrt(np.maximum(1-x*x, 0))+np.arcsin(np.clip(x, -1, 1)))/np.pi, None, 16/(3*np.pi**2),
               (4/np.pi**2)**(2/3)*1.2),
}
def draw(name, L, rng, n):
    if name == "semicircle": return np.sort(2*rng.beta(1.5, 1.5, n)-1)
    return np.sort(L.ppf(rng.random(n)))

def risk():
    out = ["law,tie,n,samples,histogram,se,slope,ends"]
    for name, L in laws.items():
        for n, reps in ((10**3, 600), (10**4, 250), (10**5, 60), (10**6, 15)):
            eps, res = n**-.5, {}
            for r in range(reps):
                x = draw(name, L, np.random.default_rng([2026, r, n]), n)
                for tie in (("data", "zero", "wall") if L.half else ("data", "wall")):
                    t, s, h, side, N = string(x, eps, tie); assert abs(N.sum()-n) < 1e-6*n
                    d = np.diff(L.cdf(t)); w = np.diff(t)
                    ls = lambda g: (g*g*w).sum()-2*(g*d).sum()+L.norm2
                    # loss of the histogram on its first and last bin, from the bin's own integral of f^2
                    e = 0.
                    for j in {0, len(h)-1}:
                        a, b = t[j], t[j+1]
                        z = a+(b-a)*(np.arange(4000)+.5)/4000
                        if name.startswith("tails"):
                            y = np.arcsinh(a)+(np.arcsinh(b)-np.arcsinh(a))*(np.arange(4000)+.5)/4000
                            z = np.sinh(y); e += ((L.f(z)-h[j])**2*np.cosh(y)).mean()*(np.arcsinh(b)-np.arcsinh(a))
                        else: e += ((L.f(z)-h[j])**2).mean()*(b-a)
                    res.setdefault(tie, []).append((ls(h), ls(s), e))
            for tie, v in res.items():
                v = np.array(v)*n**(2/3)/L.J; m = v.mean(0)
                out.append(f"{name},{tie},{n},{reps},{m[0]:.3f},{v[:,0].std(ddof=1)/reps**.5:.3f},{m[1]:.3f},{m[2]:.3f}")
                print(out[-1], flush=True)
    open(os.path.join(here, "risk.csv"), "w").write("\n".join(out)+"\n")

if __name__ == "__main__" and sys.argv[1:] == ["risk"]: risk()

# ---- sample by sample: (2), Lemmas 2 and 3, the heights, with every kind of end ----
class View:
    """The string as seen from left or right (mir), so that sigma*f is nonincreasing on the piece in question."""
    def __init__(v, x, t, s, tie, f, F, brk, eps, mir):
        n = len(x); v.eps, v.tie = eps, tie
        if mir:
            v.x, v.t, v.s = -x[::-1], -t[::-1], s[::-1]
            v.f, v.F, v.brk = (lambda u: f(-u)), (lambda u: 1-F(-u)), [-b for b in brk[::-1]]
        else: v.x, v.t, v.s, v.f, v.F, v.brk = x, t, s, f, F, list(brk)
        v.L, v.U = v.t[0], v.t[-1]
        v.Fr = lambda u: np.searchsorted(v.x, u, "right")/n
        v.Fl = lambda u: np.searchsorted(v.x, u, "left")/n
        v.wall = tie == "wall"
    def R(v, x, h, extra):
        """sup (|Gamma|-eps)+/(z-y) and sup of |Gamma|/(z-y) over z-y >= h, for y <= x <= z at observations and extra points."""
        c = np.r_[v.x, v.L, v.U, x, x-h, x+h, extra]; c = c[(c >= v.L) & (c <= v.U)]
        y, z = c[c <= x], c[c >= x]
        gy = np.stack([v.Fl(y)-v.F(y), v.Fr(y)-v.F(y)]); gz = np.stack([v.Fl(z)-v.F(z), v.Fr(z)-v.F(z)])
        G = np.abs(gz[:, None, :, None]-gy[None, :, None, :]).max((0, 1)); W = z[:, None]-y[None, :]
        with np.errstate(divide="ignore", invalid="ignore"):
            r = np.where(W > 0, np.maximum(G-v.eps, 0)/W, 0).max(); q = np.where(W >= h*(1-1e-12), G/W, 0).max()
        return r, q
    def osc(v, x, h, lo, hi):
        g = np.r_[np.linspace(max(x-h, lo), min(x+h, hi), 201), [b for b in v.brk[1:-1] if abs(b-x) <= h]]
        return np.abs(v.f(g)-v.f(x)).max()
    def piece(v, x): return min(max(np.searchsorted(v.brk, x)-1, 0), len(v.brk)-2)
    def end(v, j):                             # q, z and the point t of Delta
        last = j == len(v.brk)-2; q = v.brk[j+1]
        if not last: return q, q, q, last
        lo, hi = v.L, v.U                      # F(t) = 1-eps by bisection; on the good event t <= U
        for _ in range(80):
            m = (lo+hi)/2
            if v.F(m) < 1-v.eps: lo = m
            else: hi = m
        return q, v.U, lo, last
    def Delta(v, sg, x, t): return sg*(v.f(x)*(t-x)-(v.F(t)-v.F(x))) if x < t else 0.
    def d(v, sg, j):
        q, z, t, last = v.end(j); lo = max(v.brk[j], v.L); hi = t
        if v.Delta(sg, lo, t) < 3*v.eps: return None
        for _ in range(60):
            m = (lo+hi)/2
            if v.Delta(sg, m, t) >= 3*v.eps: lo = m
            else: hi = m
        return lo
    def slope(v, x): return v.s[min(max(np.searchsorted(v.t, x, "right")-1, 0), len(v.s)-1)]
    def comp(v, sg, x):
        i = min(max(np.searchsorted(v.t, x, "right")-1, 0), len(v.s)-1); w = sg*v.s[i]; a = b = i
        while a > 0 and sg*v.s[a-1] >= w: a -= 1
        while b < len(v.s)-1 and sg*v.s[b+1] >= w: b += 1
        return w, v.t[a], v.t[b+1]

def check():
    g2 = lambda x: np.maximum(x, 0)*np.exp(-np.maximum(x, 0))
    G2 = lambda x: 1-(1+np.maximum(x, 0))*np.exp(-np.maximum(x, 0))
    from scipy.optimize import brentq, minimize_scalar
    b = lambda x: .5*phi(x)+.5*phi((x-3)/.6)/.6
    dip = minimize_scalar(lambda x: b(x), bounds=(.5, 2.8), method="bounded").x
    m1 = minimize_scalar(lambda x: -b(x), bounds=(-1, 1), method="bounded").x
    m2 = minimize_scalar(lambda x: -b(x), bounds=(2, 4), method="bounded").x
    I = np.inf
    E = laws["exponential"]
    D = {"normal": (phi, special.ndtr, [-I, 0, I], lambda r, n: r.standard_normal(n), 0),
         "heavy": (hf, laws["tails |x|^-1.2"].cdf, [-I, 0, I], lambda r, n: laws["tails |x|^-1.2"].ppf(r.random(n)), 0),
         "bimodal": (b, lambda x: .5*special.ndtr(x)+.5*special.ndtr((x-3)/.6), [-I, m1, dip, m2, I],
                     lambda r, n: np.where(r.random(n) < .5, r.standard_normal(n), 3+.6*r.standard_normal(n)), 0),
         "exponential": (E.f, E.cdf, [0, I], lambda r, n: r.exponential(size=n), 1),
         "gamma2 half-line": (g2, G2, [0, 1, I], lambda r, n: r.gamma(2, size=n), 1),
         "gamma2 line": (g2, G2, [-I, 1, I], lambda r, n: r.gamma(2, size=n), 0)}
    names = ["tube", "slope >= 0", "heights", "Lemma 2a", "Lemma 2b", "Lemma 3", "wall end, crude", "harmless peak",
             "control 2a", "control 3"]   # the controls drop a condition, so they should be violated
    N = dict.fromkeys(names, 0); bad = dict.fromkeys(names, 0)
    def test(k, ok): N[k] += 1; bad[k] += not ok
    tol = 1e-7
    r = 0
    for _ in range(1040):
        for name, (f, F, brk, dr, half) in D.items():
            rng = np.random.default_rng([7, r]); r += 1
            n = int(rng.choice([60, 120, 250])); eps = rng.uniform(.4, 2.5)*n**(-2/3); x = np.sort(dr(rng, n))
            for tie in (("data", "zero") if half else ("data", "wall")):
                t, s, h, side, cnt = string(x, eps, tie); w = np.diff(t); L, U = t[0], t[-1]
                Y = np.r_[eps if tie == "wall" else 0, 0*s]; Y = Y[0]+np.r_[0, np.cumsum(s*w)]
                S = np.interp(x, t, Y); i = np.arange(1, n+1); inn = (x > L) & (x < U)
                test("tube", (S[inn] >= (i/n-eps)[inn]-tol).all() and (S[inn] <= ((i-1)/n+eps)[inn]+tol).all())
                test("slope >= 0", s.min() >= -tol); test("heights", abs(cnt-np.round(cnt)).max() < 1e-6 and cnt.min() >= -tol)
                if F(L) > eps or 1-F(U) > eps or any(not L < c < U for c in brk[1:-1]): continue
                H = n**(-1/3)*rng.choice([.3, 1, 2])
                views = {m: View(x, t, s, tie, f, F, brk, eps, m) for m in (0, 1)}
                lo, hi = brk[0], brk[-1]
                def err(V, y):
                    a, c = (-hi, -lo) if V is views[1] else (lo, hi)
                    q, Q = V.R(y, H, np.array(V.brk[1:-1])); return V.osc(y, H, a, c)+q+Q
                for x0 in np.r_[rng.uniform(L, U, 4), F and rng.choice(x[1:-1], 5)+1e-9]:
                    if not L < x0 < U: continue
                    for m in (0, 1):
                        V = views[m]; y = -x0 if m else x0; j = V.piece(y)
                        p1, q1 = max(V.brk[j], V.L), min(V.brk[j+1], V.U)
                        sg = 1 if V.f(p1) > V.f(q1) else -1
                        q, z, tt, last = V.end(j); v, a, c = V.comp(sg, y); g = sg*V.f(y)
                        if V.wall and sg < 0 and y-H < V.L:      # f nondecreasing in the tail, bounded by f
                            test("wall end, crude", v-g <= f(x0)+tol); continue
                        plain = (c <= q and (c < V.U or V.wall)) or V.Delta(sg, y, tt) >= 3*eps
                        if plain: test("Lemma 2a", v-g <= err(V, y)+tol)
                        else:
                            test("control 2a", v-g <= err(V, y)+tol)
                            G = max(abs(A(z)-B(y)-V.F(z)+V.F(y)) for A in (V.Fr, V.Fl) for B in (V.Fr, V.Fl))
                            if z > y: test("Lemma 2b", v-g <= (2*eps+G)/(z-y)+tol)
                            d = V.d(sg, j)
                            if d is None: continue
                            e, pts = err(V, d), [d, y, z]
                            if not last:
                                W = views[1-m]; j2 = W.piece(-V.brk[j+2]) if np.isfinite(V.brk[j+2]) else 0
                                j2 = len(V.brk)-2-(j+1); d2 = W.d(sg, j2)
                                if d2 is None: continue
                                e += err(W, d2); pts.append(-d2)
                            vals = np.r_[V.f(np.array(pts)), 0 if last and not np.isfinite(q) else V.f(z)]
                            test("control 3", v-g <= (vals.max()-vals.min())/2+tol)
                            test("Lemma 3", v-g <= vals.max()-vals.min()+e+V.R(y, H, np.array(V.brk[1:-1]))[0]+tol)
                # section 6, (C)
                V = views[0]; Fr, Fl = V.Fr, V.Fl
                for k in range(1, len(s)-1):
                    if side[k] == 1 and side[k+1] == -1:
                        A = k-1
                        while A > 0 and side[A] != -1: A -= 1
                        if tie == "wall" and A == 0: continue
                        a1, a, b1 = t[A], t[k], t[k+1]; j = V.piece(b1)
                        if a1 >= brk[j] and f(a1) > f(b1):
                            GI = abs(Fr(b1)-Fl(a)-F(b1)+F(a))
                            if GI < eps/2:
                                test("harmless peak", max(abs(Fl(a)-B(a1)-F(a)+F(a1)) for B in (Fr, Fl)) >= eps/2*(b1-a1)/(b1-a)-tol)
    print("samples", r)
    for k in names: print(f"{k:18s} checks {N[k]:7d}  violations {bad[k]}")

if __name__ == "__main__" and sys.argv[1:] == ["check"]: check()
