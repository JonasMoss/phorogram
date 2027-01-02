"""Checks for varying-slope-referee.md. Written without use of the author's program.
e is constant on mesh cells, so g and d are linear there and all integrals are exact."""
import itertools
import numpy as np
rng = np.random.default_rng(7)


class Model:
    """x: mesh points, dW: increments, e: slope error on the cells."""
    def __init__(s, x, dW, e):
        s.x, s.h, s.e, s.n = x, np.diff(x), e, len(e)
        cum = lambda v: np.concatenate([[0], np.cumsum(v)])
        d = cum(e*s.h)
        mean = ((d[1:]+d[:-1])/2*s.h).sum()/(x[-1]-x[0])
        d -= mean
        s.d2 = (s.h*(d[1:]**2+d[1:]*d[:-1]+d[:-1]**2)/3).sum()
        s.W, s.D = cum(dW), cum((d[1:]+d[:-1])/2*s.h)
        s.A = s.W-s.D                               # integral of xi-d
        g = x-x[0]+d
        s.g1 = cum((g[1:]+g[:-1])/2*s.h)
        s.g2 = cum(s.h*(g[1:]**2+g[1:]*g[:-1]+g[:-1]**2)/3)

    def G(s, i, j):
        return s.g2[j]-s.g2[i]-(s.g1[j]-s.g1[i])**2/(s.x[j]-s.x[i])

    def N(s, i, j):
        return (s.A[j]-s.A[i])**2/(s.x[j]-s.x[i])

    def best(s, om=0., kap=1., cap=10**9):
        v, p = np.zeros(s.n+1), np.zeros(s.n+1, int)
        for j in range(1, s.n+1):
            i = np.arange(max(0, j-cap), j)
            t = v[i]+s.N(i, j)+kap*(s.G(i, j)+om)
            k = t.argmin(); v[j], p[j] = t[k], i[k]
        c = [s.n]
        while c[-1]: c.append(p[c[-1]])
        return np.array(c[::-1])

    def tot(s, c, om=0., kap=1.):
        i, j = c[:-1], c[1:]
        return s.N(i, j).sum()+kap*(s.G(i, j).sum()+om*len(i))

    def heights(s, c, A=None):
        A = s.A if A is None else A
        return np.repeat(np.diff(A[c])/np.diff(s.x[c]), np.diff(c))

    def Q(s, c, psi):
        """<D-HD, u+xi> computed from its definition."""
        q, out = s.x, 0.
        D = np.concatenate([[0], np.cumsum(psi*s.h)])
        for i, j in zip(c[:-1], c[1:]):
            h, a, b = s.h[i:j], D[i:j], D[i+1:j+1]
            m = ((a+b)/2*h).sum()/h.sum()
            a, b = a-m, b-m
            u, w = q[i:j], q[i+1:j+1]
            out += (h*(2*a*u+a*w+b*u+2*b*w)/6).sum()     # int (D-HD) u
            out += ((a+b)/2*np.diff(s.W)[i:j]).sum()       # dW spread evenly on cells
        return out


def rough(n, a):
    k = rng.integers(1, n+1)
    return a*np.repeat(rng.choice([-1., 1.], n//k+1)*rng.random(n//k+1)**.3, k)[:n]


def rcuts(n):
    return np.concatenate([[0], np.flatnonzero(rng.random(n-1) < rng.random())+1, [n]])


def rmodel(n, T, a):
    return Model(np.linspace(0, T, n+1), rng.normal(size=n)*np.sqrt(T/n), rough(n, a))


def section1():
    bad, re, rm = 0., 0., 0.
    for _ in range(2000):
        m = rmodel(40, 6., .25); z = Model(m.x, np.diff(m.W), 0*m.e)
        c, c2 = rcuts(40), rcuts(40); r = np.union1d(c, c2)
        S = lambda c: z.tot(c)+2*m.Q(c, m.e)
        bad = max(bad, abs(S(c)-S(c2)-m.tot(c)+m.tot(c2)))
        zero = Model(m.x, 0*m.h, 0*m.e)
        fall = zero.tot(c)-zero.tot(r)
        if fall > 1e-9:
            re = max(re, abs(zero.Q(c, m.e)-zero.Q(r, m.e))/(.25*fall))
        Me = lambda c: m.Q(c, m.e)-zero.Q(c, m.e)
        L = lambda c: np.interp(m.x, m.x[c], m.W[c])
        df = np.abs(L(c)-L(c2)); up = .25*(m.h*(df[1:]+df[:-1])/2).sum()
        if up > 1e-9: rm = max(rm, abs(Me(c)-Me(c2))/up)
    print(f'(1): largest error {bad:.1e}.  B_e under refinement, ratio to bound {re:.3f}.  M_e, ratio {rm:.3f}')


def lemma1():
    n, T, om = 9, 5., .05
    parts = [np.array([0, *[i+1 for i in range(n-1) if b >> i & 1], n]) for b in range(2**(n-1))]
    x = np.linspace(0, T, n+1); e = rough(n, .125)
    print('Lemma 1: theta, image freq, formula, lower bound, P(margin), worst margin/(theta) on image')
    for th in (.02, .1, .3, .5):
        kap = 1/(1-th); R = 20000; img = mar = cnt = 0; worst = 9
        H = np.zeros((len(parts), n, n))
        for k, c in enumerate(parts):
            for i, j in zip(c[:-1], c[1:]): H[k, i:j, i:j] = 1/(j-i)
        h = T/n
        m = Model(x, np.zeros(n), e); dbar = np.diff(m.D)/h
        G = np.array([m.G(c[:-1], c[1:]).sum()+om*(len(c)-1) for c in parts]); size = np.array([len(c)-1 for c in parts])
        xi = rng.normal(size=(R, n))/np.sqrt(h)
        for y in xi:
            a = H@(y-dbar); Ne = h*(a*a).sum(1)
            cnt += size[(Ne+kap*G).argmin()]
            # y as an image point
            s = Ne+G; k = s.argmin(); d2 = h*((a-a[k])**2).sum(1)
            ok = np.all(s-s[k] >= th/5*d2-1e-12); mar += ok
            xx = y+th/(1-th)*a[k]; b = H@(xx-dbar)
            if (h*(b*b).sum(1)+kap*G).argmin() == k:
                img += 1; q = d2 > 1e-12
                worst = min(worst, ((s-s[k])[q]/d2[q]).min()/th)
        # formula, sampled with variance 2.5 (importance weights), which keeps its variance finite
        v = []
        for _ in range(60):
            y = rng.normal(size=(n, 5000))/np.sqrt(h); z = np.sqrt(2.5)*y
            a = H@(z-dbar[:, None]); Ne = h*(a*a).sum(1)
            k = (Ne+kap*G[:, None]).argmin(0); i = np.arange(5000)
            v.append((1-th)**size[k]*np.exp(th*h*(z*a[k, :, i].T).sum(0)-th**2*Ne[k, i]/2
                                            -.75*h*(y*y).sum(0))*2.5**(n/2))
        v = np.concatenate(v); form, se = v.mean(), v.std()/len(v)**.5
        print(f'  {th:4} {img/R:.4f} {form:.4f} (se {se:.4f}) {max(0, 1-th*(cnt/R+m.d2)):.4f} {mar/R:.4f} {worst:.5f}')


def lemma4():
    r2 = r3 = rl = 0.; merge = 0.; used = 0
    for _ in range(3000):
        n, T = 64, rng.choice([2., 4., 8.]); om = rng.choice([0., 1e-3, 1e-2])
        a = rng.choice([.01, .06, .125]); m = rmodel(n, T, a); ep = m.e+rough(n, .125)
        ep = np.clip(ep, -.125, .125); mp = Model(m.x, np.diff(m.W), ep)
        P, Pp = m.best(om), mp.best(om); R = np.union1d(P, Pp)
        hh = np.diff(m.A[P])/np.diff(m.x[P]); mg = np.diff(m.g1[P])/np.diff(m.x[P])
        if len(hh) > 1: merge = max(merge, (np.abs(np.diff(hh))/np.diff(mg)).max())
        if len(R) == len(P) == len(Pp): continue
        used += 1
        psi = rough(n, 1.); D = np.concatenate([[0], np.cumsum(psi*m.h)])
        gp = Model(m.x, 0*m.h, m.e)
        fall = gp.G(P[:-1], P[1:]).sum()-gp.G(R[:-1], R[1:]).sum()
        I1 = np.concatenate([[0], np.cumsum(m.h*(D[1:]+D[:-1])/2)])
        HD = lambda c: m.heights(c, I1)
        if fall > 1e-9:
            r2 = max(r2, abs((m.h*(HD(R)-HD(P))*(m.heights(R, m.g1)-m.heights(P, m.g1))).sum())/fall)
        eps = np.sqrt((m.h*(m.heights(P)-m.heights(Pp))**2).sum())
        rl = max(rl, abs(m.Q(P, psi)-m.Q(Pp, psi))/(T**1.5*eps+om*(len(P)+len(Pp))))
        f = np.interp(m.x, m.x[P], m.A[P])-np.interp(m.x, m.x[Pp], m.A[Pp])
        for A, B in ((P, Pp), (Pp, P)):
            for z in np.setdiff1d(A, B):
                k = np.searchsorted(B, z); l, r = m.x[B[k-1]], m.x[B[k]]
                h, t = r-l, min(m.x[z]-l, r-m.x[z])
                b = m.G(B[k-1], B[k])-m.G(B[k-1], z)-m.G(z, B[k])
                assert b >= t*h*h/20
                r3 = max(r3, 2/3*b/(2*f[z]**2/t+h*abs(f[z])/4+om+1e-15))
    print(f'Lemma 2, merging: |a_I-a_J|/(m_J-m_I) at most {merge:.3f} (kappa=1, so at most 1)')
    print(f'Lemma 4, {used} pairs: (2) ratio {r2:.3f} (at most 1.333), (3) ratio {r3:.3f} (at most 1), lemma without K {rl:.3f}')


def counts():
    T, n = 8., 4096; rs = [2.**-k for k in range(1, 10)]; tot = np.zeros(len(rs))
    for _ in range(40):
        c = rmodel(n, T, .125).best(cap=2048)
        tot += [len(np.unique((c*T/n)//r)) for r in rs]
    tot /= 40*T
    print('Lemma 2: cells with cuts per length, r=2^-1..2^-9:', *(f'{v:.2f}' for v in tot))
    print('   local exponents', *(f'{np.log2(b/a):.2f}' for a, b in zip(tot, tot[1:])))


def forced():
    h, tau, eps, Lam = 1e-3, 4e-4, 1e-5, 1e4; ok = tr = 0
    for _ in range(300):
        side = lambda: np.unique(np.concatenate([tau*rng.random(25)**2, [tau], np.linspace(.03, 1, 30), 1+np.sort(rng.random(40))*5]))
        r, l = side(), side(); x = np.concatenate([-l[::-1], [0], r]); u = np.abs(x)
        W = np.where(u <= tau, -Lam*u*(1+rng.random(len(x))*rng.choice([0, 1, 30])),
            np.where(u < 1-tau, -2-3*rng.random(len(x)), h+eps*(1+u)*rng.uniform(-1, 1, len(x))))
        e = 1e-6*rng.choice([-1., 1.], len(x)-1)
        c = Model(x, np.diff(W), e).best(om=1e-8); tr += 1; ok += len(l) in c
    print(f'Forced cut with varying e and penalty: {ok} of {tr}')


section1(); lemma1(); lemma4(); counts(); forced()
