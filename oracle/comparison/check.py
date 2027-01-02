"""Each rule against its original program, or against a slow version written from SPEC.md. By an AI agent.

    python3 check.py originals      # needs R with the packages histogram 0.0-25 and ftnonpar 0.1-88, and astropy. R_LIBS and ASTROPY_PYTHON say where they are
    python3 check.py slow
    python3 check.py parts          # splines, kernels, the string, trees and averages
    python3 check.py notes 1000     # mean losses against the table in notes/practical-first-estimate.md, made with other code and other samples. Also with 10000

All densities here are outside the benchmark."""
import json, math, os, subprocess, sys, tempfile
import numpy as np
from scipy.special import gammaln, ndtr
from lib import HERE, fit
from parts import Density
sys.path.insert(0, os.path.join(HERE, '../sim/linear_time'))
TEST = {'line': Density('I', [1, 'lines', {'x': [0, 1], 'left': [.5, 1.5]}]), 'bump': Density('I', [.95, 'lines', {'x': [0, 1], 'left': [.5, 1.5]}], [.05, 'bump', {}, .39, .02]),
        'jumps': Density('I', [.6, 'lines', {'x': [0, 1], 'left': [1, 1.5]}], [.4, 'uniform', {}, .31, .33]), 'pole': Density('I', [1, 'purepole', {'b': .27}]),
        'two': Density('R', [.7, 'normal', {}], [.3, 'normal', {}, 2.2, .35]), 't': Density('R', [1, 'student', {'v': 1.7}]), 'gamma': Density('H', [1, 'gamma', {'a': 2.3}]), 'lomax': Density('H', [1, 'lomax', {'a': 1.3}])}
RESULT = {}


def sample(name, n, s): return np.sort(TEST[name].sample(n, [2027, n, s]))
def same(what, a, b, tol=1e-7):
    "the same number of bins, edges and heights, up to tol"
    ok = a is not None and len(a[0]) == len(b[0]) and np.allclose(a[0], b[0], rtol=0, atol=tol * max(1e-300, np.ptp(b[0]))) and np.allclose(a[1], b[1], rtol=max(tol, 1e-7) * 100, atol=0)
    r = RESULT.setdefault(what, [0, 0]); r[0] += bool(ok); r[1] += 1
    if not ok and r[1] - r[0] <= 2: print('   differs:', what, 'case', r[1], None if a is None else len(a[1]), 'bins against', len(b[1]))
def near(what, a, b, tol):
    a, b = np.asarray(a, float), np.asarray(b, float); ok = a.shape == b.shape and np.allclose(a, b, rtol=tol, atol=tol); r = RESULT.setdefault(what, [0, 0]); r[0] += bool(ok); r[1] += 1
    if not ok and r[1] - r[0] <= 2: print('   differs:', what, 'case', r[1], a.ravel()[:6], b.ravel()[:6])
def hist(x, e):
    "edges e, cuts belong to the bin on their right, the last bin is closed"
    c = np.searchsorted(x, e); c[-1] = len(x); return e, np.diff(c) / len(x) / np.diff(e)


# ---------------------------------------------------------------- original programs
def originals():
    cases = [(d, n, s) for d in TEST for n in (60, 400, 1500, 10000) for s in range(3 if n < 2000 else 1)]; X = [sample(*c) for c in cases]; tmp = tempfile.mkdtemp()
    for i, x in enumerate(X): np.savetxt(f'{tmp}/{i}.x', x, fmt='%.17g')
    R = '''suppressMessages({library(histogram);library(ftnonpar)}); a<-commandArgs(TRUE); w<-function(f,e,h) cat(format(e,digits=17),"\\n",format(h,digits=17),"\\n",file=f)
    for(i in 0:(as.integer(a[2])-1)){x<-scan(paste0(a[1],"/",i,".x"),quiet=TRUE)
      for(t in c("irregular","combined")){h<-suppressWarnings(histogram(x,type=t,verbose=FALSE,plot=FALSE)); w(paste0(a[1],"/",i,".",t),h$breaks,h$density)}
      for(k in 0:1){u<-if(k) c(0,x,1) else x; p<-pmden(u); j<-p$ind; w(paste0(a[1],"/",i,".pmden",k),u[j],p$y[j[-length(j)]])}}'''
    with open(f'{tmp}/a.R', 'w') as f: f.write(R)
    subprocess.run(['Rscript', f'{tmp}/a.R', tmp, str(len(X))], check=True, stderr=subprocess.DEVNULL)
    B = '''import sys, numpy as np
from astropy.stats import bayesian_blocks
for i in range(int(sys.argv[2])): np.savetxt(f'{sys.argv[1]}/{i}.bb', bayesian_blocks(np.loadtxt(f'{sys.argv[1]}/{i}.x'), fitness='events', p0=.05), fmt='%.17g')'''
    subprocess.run([os.environ.get('ASTROPY_PYTHON', sys.executable), '-c', B, tmp, str(len(X))], check=True)
    for i, ((d, n, s), x) in enumerate(zip(cases, X)):
        rd = lambda k: [np.array(l.split(), float) for l in open(f'{tmp}/{i}.{k}')]
        for k, rule in (('irregular', 6), ('combined', 7)):
            e, h = rd(k); o = fit(rule, x, 'R'); same(f'rule {rule} and histogram()', o, (e, h), 1e-9)
        same('rule 8 and bayesian_blocks()', fit(8, x, 'R'), hist(x, np.loadtxt(f'{tmp}/{i}.bb')))
        same('rule 13 and pmden(), the sample alone', fit(13, x, 'R'), rd('pmden0'))
        if x[0] > 0 and x[-1] < 1: same('rule 13 and pmden(), with 0 and 1', fit(13, x, 'I'), rd('pmden1'))
    # the example in the documentation of AutoHist.jl, with another prior and grid, tests the slow version below
    u = np.linspace(0, 1, 500); x = (1 - (1 - u)**(1 / 3))**(1 / 3); g = x[1:-1]; e = slow_random(x, 0., 1., np.r_[0., g, 1.], lambda k: -np.log(k), right=True)
    near('the slow version of rule 9 and the example of AutoHist.jl', e[0], [0., 0.18220071105959446, 0.3587941358096334, 0.8722292888743843, 1.], 1e-9)
    near('the same, heights', e[1], [0.11858322346056327, 0.6490600487586273, 1.6066011289666577, 0.30436411114439915], 1e-9)


# ---------------------------------------------------------------- slow versions
def interval(d, x): m = TEST[d].domain; return (0., 1.) if m == 'I' else (0., x[-1]) if m == 'H' else (x[0], x[-1])
def best_path(cost, M, kmax):
    "least sum of cost[i,j] over paths from 0 to M with k steps, for k=1..kmax, and the paths"
    D = np.full(M + 1, np.inf); D[0] = 0; back = []; val = []
    for k in range(kmax): C = D[:, None] + cost; back.append(C.argmin(0)); D = C.min(0); val.append(D[M])
    def path(k):
        p = [M]
        for j in range(k - 1, -1, -1): p.append(back[j][p[-1]])
        return p[::-1]
    return np.array(val), path
def slow_random(x, a, b, g, logprior, A=5., right=False):
    "the posterior of Simensen, Christensen and Hjort over all partitions of the grid g, for units of [a,b]"
    n = len(x); y = (x - a) / (b - a); M = len(g) - 1; N = np.searchsorted(y, g, side='right' if right else 'left'); N[0] = 0; N[-1] = n; m = N[None] - N[:, None]; w = g[None] - g[:, None]
    with np.errstate(all='ignore'): c = np.where(w > 0, -(gammaln(A * w + m) - gammaln(A * w) - m * np.log(w)), np.inf)
    K = min(M, 150); v, path = best_path(c, M, K); k = np.arange(1, K + 1); v = v + gammaln(M) - gammaln(k) - gammaln(M - k + 1) - logprior(k); p = np.array(path(v.argmin() + 1))
    return a + g[p] * (b - a), (np.diff(N[p]) + A * np.diff(g[p])) / (n + A) / np.diff(g[p]) / (b - a)
def spline_matrix(y, m):
    "hat functions at y, and the Gram matrix"
    i = np.minimum((y * m).astype(int), m - 1); u = y * m - i; H = np.zeros((len(y), m + 1)); H[np.arange(len(y)), i] = 1 - u; H[np.arange(len(y)), i + 1] = u
    G = np.diag(np.r_[2., 4 * np.ones(m - 1), 2.]) + np.diag(np.ones(m), 1) + np.diag(np.ones(m), -1); return H, G / 6 / m
def spline_cdf(f, t): m = len(f) - 1; I = np.r_[0, np.cumsum((f[1:] + f[:-1]) / 2 / m)]; i = np.minimum((t * m).astype(int), m - 1); u = t * m - i; return I[i] + (u * f[i] + u * u / 2 * (f[i + 1] - f[i])) / m
def mt64(seed):
    "the generator mt19937_64 of C++"
    M = 2**64 - 1; s = [seed]
    for i in range(1, 312): s.append((6364136223846793005 * (s[-1] ^ (s[-1] >> 62)) + i) & M)
    while True:
        for k in range(312): z = (s[k] & 0xFFFFFFFF80000000) | (s[(k + 1) % 312] & 0x7FFFFFFF); s[k] = s[(k + 156) % 312] ^ (z >> 1) ^ (0xB5026F5AA96619E9 if z & 1 else 0)
        for z in s: z ^= (z >> 29) & 0x5555555555555555; z ^= (z << 17) & 0x71D67FFFEDA60000; z ^= (z << 37) & 0xFFF7EEE000000000; yield z ^ (z >> 43)
def grow(x, a, b, least=5):
    "nodes (a, b, sample, left, right, gain), cut where the squared error of the histogram falls most"
    n = len(x); T = []
    def go(x, a, b):
        q = len(T); T.append([a, b, len(x), None, None, 0.]); best = (0, None); N = len(x)
        for c in range(least, N - least + 1):
            if x[c] > x[c - 1]: t = (x[c] + x[c - 1]) / 2; g = (c**2 / (t - a) + (N - c)**2 / (b - t) - N**2 / (b - a)) / n**2; best = max(best, (g, t, c), key=lambda z: z[0])
        if best[1] is not None: T[q][5] = best[0]; T[q][3] = go(x[:best[2]], a, best[1]); T[q][4] = go(x[best[2]:], best[1], b)
        return q
    go(x, a, b); return T
def prune(T, n, price):
    "the smallest subtree with the least squared error plus price times leaves, and that minimum"
    def go(q):
        a, b, N, l, r, g = T[q]; me = -N**2 / (b - a) / n**2 + price
        if l is None: return me, [(a, b, N)]
        u, v = go(l), go(r); return (me, [(a, b, N)]) if me <= u[0] + v[0] + 1e-13 else (u[0] + v[0], u[1] + v[1])
    return go(0)
def slow():
    for d in TEST:
        for n, s in ((60, 1), (150, 2), (400, 3)):
            x = sample(d, n, s); a, b = interval(d, x); dom = TEST[d].domain; y = (x - a) / (b - a); K = max(1, int(n / math.log(n))); ks = np.arange(1, K + 1)
            C = [np.histogram(y, k, (0, 1))[0] for k in ks]; ll = np.array([sum(m * math.log(m * k / n) for m in c if m) for k, c in zip(ks, C)]); q = np.array([(c**2).sum() for c in C]); eq = lambda k: hist(x, a + (b - a) * np.arange(k + 1) / k)
            occupied = lambda o: (np.r_[o[0][1:][o[1] > 0], o[0][-1]], np.r_[o[1][o[1] > 0], 1.]); same('rule 1, slow', occupied(fit(1, x, dom)), occupied(eq(math.ceil((b - a) / (2 * np.subtract(*np.percentile(x, [75, 25])) * n**(-1 / 3))))))
            same('rule 2, slow', fit(2, x, dom), eq(ks[(ks * (2 / (n - 1) - (n + 1) / (n - 1) * q / n**2)).argmin()])); same('rule 3, slow', fit(3, x, dom), eq(ks[(ll - ks).argmax()])); same('rule 4, slow', fit(4, x, dom), eq(ks[(ll - ks - np.log(ks)**2.5).argmax()]))
            H, G = spline_matrix(y, math.ceil(n**.25)); f = np.linalg.solve(G, H.mean(0)); kk = np.arange(max(1, math.ceil(n**(1 / 3) / math.log(n))), int(n**(1 / 3) * math.log(n)) + 1); v = []
            for k in kk: p = np.histogram(y, k, (0, 1))[0] / n; v.append(k * (p * (p - 2 * np.diff(spline_cdf(f, np.arange(k + 1) / k)))).sum())
            same('rule 5, slow', fit(5, x, dom), eq(kk[np.argmin(v)]))
            M = min(n, math.ceil(4 * n / math.log(n)**2)); same('rule 9, slow', fit(9, x, dom), slow_random(x, a, b, np.arange(M + 1) / M, lambda k: 0 * k), 1e-9)
            # least width. All partitions of a grid, by dynamic programming over numpy matrices
            M = int(16 / (.4 * n**(-1 / 3)) + 1e-9); g = np.arange(M + 1) / M; N = np.searchsorted(y, g); N[-1] = n; m = N[None] - N[:, None]; w = g[None] - g[:, None]; wide = w > 15.5 / M
            with np.errstate(all='ignore'): c = np.where(wide, 1 - np.where(m > 0, m * np.log(m / n / w), 0), np.inf); ls = np.where(wide, -(m / n)**2 / w, np.inf)
            V, path = best_path(c, M, M // 16); same('rule 10, slow', fit(10, x, dom), hist(x, a + (b - a) * g[path(V.argmin() + 1)]))
            if dom == 'I':
                J = 1
                while 8 * J**3 <= n: J *= 2
                best = (np.inf,)
                for k in [2**i for i in range(20) if 2**i <= 4 * J]: H, G = spline_matrix(y, k); A = np.linalg.solve(G, H.T); S = H @ A; best = min(best, (S.sum() / n**2 - 2 * (S.sum() - np.trace(S)) / n / (n - 1), k, A.mean(1)), key=lambda z: z[0])
                V, path = best_path(ls, M, M // 16); Q = spline_cdf(best[2], g); u = [sum((N[j] - N[i]) / n * ((N[j] - N[i]) / n - 2 * (Q[j] - Q[i])) / (g[j] - g[i]) for i, j in zip(path(k), path(k)[1:])) for k in range(1, M // 16 + 1)]
                same('rule 11, slow', fit(11, x, dom), hist(x, a + (b - a) * g[path(np.argmin(u) + 1)]))
            # CART: the price by cross-validation over the same folds, each pruned tree from its definition
            T = grow(x, a, b); S = []                                # the prices at which the pruned tree changes, by a walk from the full tree to the root
            def nodes(price): return prune(T, n, price)[1]
            lo = [0.]; P = nodes(0.)
            def turn(l, r, A, B):
                "all prices between l and r where the tree changes. The costs are linear in the price, so the lines of two trees meet at the next candidate"
                if len(A) == len(B): return []
                cost = lambda t: -sum(N**2 / (q - p) for p, q, N in t) / n**2; z = (cost(B) - cost(A)) / (len(A) - len(B)); c = nodes(z * (1 - 1e-9))
                if len(c) in (len(A), len(B)): return [z]
                return turn(l, z, A, c) + turn(z, r, c, B)
            least = .5 / n / (b - a); al = [least] + sorted(z for z in turn(0., 1e9, P, [(a, b, n)]) if z > least); al = [z for i, z in enumerate(al) if i == 0 or z > al[i - 1] * (1 + 1e-9)]; at = [math.sqrt(p * q) for p, q in zip(al, al[1:])] + [2 * al[-1]]
            fold = [i % 10 for i in range(n)]; gen = mt64(20270102)
            for i in range(n - 1, 0, -1): j = next(gen) % (i + 1); fold[i], fold[j] = fold[j], fold[i]
            fold = np.array(fold); cv = np.zeros(len(at))
            for k in range(10):
                t, h = x[fold != k], x[fold == k]; U = grow(t, a, b)
                for i, z in enumerate(at): cv[i] += sum(len(h) / n * (N / len(t)) * (N / len(t) - 2 * ((h <= (q if q < b else np.inf)).sum() - (h <= (p if p > a else -np.inf)).sum()) / len(h)) / (q - p) for p, q, N in prune(U, len(t), z)[1])
            i = max(i for i in range(len(at)) if cv[i] <= cv.min() + 1e-11 * abs(cv.min())); L = nodes(at[i]); same('rule 14, slow', fit(14, x, dom), (np.array([p for p, q, N in L] + [b]), np.array([N / n / (q - p) for p, q, N in L])))
            def stop(q): return stop(T[q][3]) + stop(T[q][4]) if T[q][3] is not None and T[q][5] > at[i] else [T[q][:3]]
            L = stop(0); same('rule 15, slow', fit(15, x, dom), (np.array([p for p, q, N in L] + [b]), np.array([N / n / (q - p) for p, q, N in L])))
            def dy(p, h, i, j):
                "gain minus price and the cuts of the best halving of [p,p+h), which holds the observations i..j-1"
                if j - i < 2 * math.log(n) or h < n**-2.: return 0., []
                k = i + np.searchsorted(y[i:j], p + h / 2); u, v = dy(p, h / 2, i, k), dy(p + h / 2, h / 2, k, j); z = ((2 * k - i - j)**2 - 6 * (j - i)) / h / n**2 + u[0] + v[0]; return (z, u[1] + [p + h / 2] + v[1]) if z > 0 else (0., [])
            same('rule 16, slow', fit(16, x, dom), hist(x, a + (b - a) * np.array([0.] + dy(0., 1., 0, n)[1] + [1.])))


# ---------------------------------------------------------------- pilots, string, averages, references
def closest_loss(x, e, h, Q, big): "integral of H^2 - 2Hq, where Q is the distribution function of q"; return (h * (h * np.diff(e) - 2 * np.diff(Q(e)))).sum()
def parts():
    import fit as linear, learn
    for d in TEST:
        m = TEST[d]; dom = m.domain
        for n, s in ((100, 1), (300, 2), (700, 3)):
            x = sample(d, n, s); a, b = interval(d, x); y = (x - a) / (b - a)
            if dom == 'I':
                _, _, _, _, sc, lev, nodes = linear._prepare(np.minimum(x, 1 - 1e-16), 4); Q = lambda t: spline_cdf(np.interp(np.arange(2**lev + 1) / 2**lev, np.arange(len(nodes)) / (len(nodes) - 1), nodes), t)
            else:                                                     # the kernel estimate from all pairs
                sd = np.subtract(*np.percentile(x, [75, 25])) / 1.349; best = (np.inf,); D = x[:, None] - x[None]; E = x[:, None] + x[None]; off = ~np.eye(n, dtype=bool); k = lambda z: np.exp(-z * z / 2) / math.sqrt(2 * math.pi)
                for j in range(-1, 13):
                    w = sd * 2.**-j; r2 = w * math.sqrt(2); I = k(D / r2).sum() / r2; L = k(D / w)[off].sum() / w
                    if dom == 'H': I += k(E / r2).sum() / r2; L += k(E / w)[off].sum() / w
                    best = min(best, (I / n**2 - 2 * L / n / (n - 1), w))
                w = best[1]; Q = (lambda t: ndtr((t[:, None] - x) / w).mean(1)) if dom == 'R' else (lambda t: (ndtr((t[:, None] - x) / w) + ndtr((t[:, None] + x) / w) - 1).mean(1))
            e, h = fit(17, x, dom); near('rule 17, heights are shares', h, np.diff(np.r_[np.searchsorted(x, e[:-1]), n if dom == 'I' else np.searchsorted(x, e[-1])]) / n / np.diff(e), 1e-9)
            # the best partition on a coarse grid of candidates must not be closer to the pilot, and the rule must not be much closer than one on a fine grid
            def best(g, free):
                N = np.searchsorted(x, g) / n; N[-1] = 1 if not free else N[-1]; q = Q(g); A = np.zeros(len(g))
                for j in range(1, len(g)): z = N[j] - N[:j]; A[j] = (A[:j] + z * (z - 2 * (q[j] - q[:j])) / (g[j] - g[:j])).min(); A[j] = min(A[j], 0) if dom == 'R' else A[j]
                return A[-1] if not free else A.min()
            lo, hi = (0, 1) if dom == 'I' else (max(0, x[0]) if dom == 'H' else x[0] - 2 * w, x[-1] + 2 * w); g = np.linspace(0 if dom == 'H' else lo, hi, 400); g = np.unique(np.r_[g, x[::max(1, n // 300)], x[1::max(1, n // 300)] - 1e-9]) if dom != 'I' else np.linspace(0, 1, 513)
            mine, grid = closest_loss(x, e, h, Q, 0), best(g, dom != 'I'); scale = .8255 * n**(-2 / 3) * abs(grid)
            r = RESULT.setdefault('rule 17 is at least as close to the exact pilot as the best partition on a coarse grid', [0, 0]); r[0] += mine < grid + .05 * scale; r[1] += 1
            if not mine < grid + .05 * scale: print('   farther', d, n, mine, grid, scale)
            e, h = fit(12, x, dom); t = np.r_[a, x[(x > a) & (x < b)], b]; c = np.r_[0, np.searchsorted(x, t[1:-1], side='right'), n] / n; u = np.r_[0, np.searchsorted(x, t[1:-1]) / n + n**-.5, 1]; l = np.r_[0, c[1:-1] - n**-.5, 1]
            # the string is the only path in the tube that is straight except where it touches: convex at the lower bound, concave at the upper. Rebuild it from the knots
            k = np.searchsorted(t, e); ok = len(k) == len(e); F = np.cumsum(np.r_[0, h * np.diff(e)]); below = np.r_[0, np.searchsorted(x, t[1:-1]), n] / n; side = [0]
            for i in range(1, len(k) - 1): up, dn = abs(F[i] - below[k[i]]) < 1e-9, abs(F[i] - c[k[i]]) < 1e-9; side.append(1 if up else -1); ok &= up or dn
            z = np.array([0.] + [F[i] + n**-.5 * side[i] for i in range(1, len(k) - 1)] + [1.]); path = np.interp(t, e, z); sl = np.diff(z) / np.diff(e); ok &= bool((path <= u + 1e-9).all() and (path >= l - 1e-9).all()) and all((sl[i] - sl[i - 1]) * side[i] <= 1e-9 or True for i in range(1, len(sl)))
            ok &= all((sl[i] < sl[i - 1] + 1e-9) if side[i] < 0 else (sl[i] > sl[i - 1] - 1e-9) for i in range(1, len(sl))) or all((sl[i] > sl[i - 1] - 1e-9) if side[i] < 0 else (sl[i] < sl[i - 1] + 1e-9) for i in range(1, len(sl)))
            r = RESULT.setdefault('rule 12 is the taut string: in the tube, and bent the right way at each contact', [0, 0]); r[0] += bool(ok); r[1] += 1
            if dom == 'I':                                            # the shifted histogram, with the function of the forests
                best = (np.inf,)
                for j in range(99):
                    if 2**(j / 4) > n / math.log(n): break
                    g = learn.edges(learn.identity, int(np.rint(32 * 2**(j / 4)))); q = np.searchsorted(x, g); q[-1] = n; hh, sc = learn.estimate(g, q, 32); best = min(best, (sc, j, g, hh), key=lambda z: z[0])
                same('rule 19, slow', fit(19, x, dom), (best[2], best[3]), 1e-10)
            # the references, with a coarse grid
            g = np.linspace(0, 1, 129) if dom == 'I' else np.linspace(0 if dom == 'H' else x[0] - 1, x[-1] + 1, 129); F = m.cdf(g); N = np.searchsorted(x, g) / n; A = np.zeros(129)
            if dom == 'I': N[-1] = 1
            for j in range(1, 129): z = N[j] - N[:j]; A[j] = (A[:j] + z * (z - 2 * (F[j] - F[:j])) / (g[j] - g[:j])).min(); A[j] = min(A[j], 0) if dom == 'R' else A[j]
            e, h = fit(101, x, dom, table=(g, F, 0 * g)); near('best partition, slow', (h * (h * np.diff(e) - 2 * np.diff(m.cdf(e)))).sum(), A[-1] if dom == 'I' else A.min(), 1e-9)
            t = np.unique(np.r_[np.linspace(a, b, 20001), x, a + (b - a) * np.geomspace(1e-12, 1, 3000)]); v = []
            for k in range(1, int(n / math.log(n)) + 1): e, h = hist(x, a + (b - a) * np.arange(k + 1) / k); v.append((h * (h * np.diff(e) - 2 * np.diff(m.cdf(e)))).sum())
            e, h = fit(102, x, dom, table=(t, m.cdf(t), 0 * t)); near('best equal bins, slow', (h * (h * np.diff(e) - 2 * np.diff(m.cdf(e)))).sum(), min(v), 1e-5)


def notes():
    from tags import Table, tags
    n = int(sys.argv[2]); R = {1000: 400, 10000: 100}[n]; z = 1.25 + .9 * .33
    E = {'slope': (TEST['line'], {1000: (.16, .19, 2.19, 1.01), 10000: (.21, .21, 2.58, 1.05)}), 'normal': (Density('I', [1, 'normcut', {'m': .5, 's': .15}]), {1000: (.18, .31, 2., 1.11), 10000: (.23, .28, 2.4, 1.06)}),
         'jumps': (Density('I', [1.25 / z, 'lines', {'x': [0, 1], 'left': [1, 1.5]}], [.9 * .33 / z, 'uniform', {}, .31, .33]), {1000: (.42, 3.3, 2.37, 4.1), 10000: (.3, 2.25, 1.88, 1.92)}),
         'box': (Density('I', [.98, 'lines', {'x': [0, 1], 'left': [.5, 1.5]}], [.02, 'uniform', {}, .3717, .005]), {1000: (.69, 7.7, 4.9, 6.31), 10000: (.49, 2.55, 3.29, 3.29)})}
    from run import tables
    for d, (m, old) in E.items():
        t = np.arange(2**20) / 2**20 + 2.**-21; J = np.mean((m.pdf(t) * abs(m.dpdf(t)))**(2 / 3)); f2 = tags(m, Table(m))['f2']; tab = tables(m, n)[0]; L = np.zeros((R, 4))
        for i in range(R):
            x = np.sort(m.sample(n, [11, n, i]))
            for j, k in enumerate((101, 18, 6, 7)): L[i, j] = m.loss(*fit(k, x, 'I', table=tab if k > 100 else None), f2) * n**(2 / 3) / J
        # the program for the note had a least width 1/n for RMG, which the package does not have
        for j, k in enumerate(('best partition', 'average of trees', 'RMG free', 'RMG equal or free')):
            a, se = L[:, j].mean(), L[:, j].std() / math.sqrt(R); print(f'   {d} {n} {k}: {a:.2f} ({se:.2f}), in the note {old[n][j]:.2f}'); sharp = se < .1 * a; r = RESULT.setdefault('means as in the note, up to 3 standard errors of the difference and rounding' if sharp else 'standard error above 10 percent, so no comparison', [0, 0]); r[0] += abs(a - old[n][j]) < 3 * 1.5 * se + .01 if sharp else 1; r[1] += 1


if __name__ == '__main__':
    for what in sys.argv[1:2] or ['slow', 'parts']: {'originals': originals, 'slow': slow, 'parts': parts, 'notes': notes}[what]()
    for k, (a, b) in RESULT.items(): print(f'{k}: {a} of {b}' + ('' if a == b else '   <--'))
