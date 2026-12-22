"""Predict mean and variance of the oracle count from M(N) and V(N).
E m   = n E[M(N(X))/N(X)] + edge(N(end)) at ends with f>0,   N(x)=n^(2/3) f^(4/3) |f'|^(-2/3)
Var m = n E[V(N(X))/N(X)] - n E[C(N(X))/N(X)]^2              (C: covariance with the number of points)
      + q sqrt(N0) at a point with f'=0, N0 = n^(4/5) f^(6/5) |f''|^(-2/5) (scaling of the local quadratic problem, q=0 by default: the form failed, see local-model.md)
Usage: python predict.py est.csv runs.csv+certified.csv out.csv [kappa b1 b0 q]
M = kappa sqrt(N) + b1 log N + b0 beyond the last simulated rate. q=0 is the prediction from M and V alone."""
import csv, math, sys
from collections import defaultdict
def pchip(x, y):
    n = len(x); h = [x[i+1]-x[i] for i in range(n-1)]; d = [(y[i+1]-y[i])/h[i] for i in range(n-1)]; m = [d[0]]
    for i in range(1, n-1): m.append(0 if d[i-1]*d[i] <= 0 else 3*(h[i-1]+h[i])/((2*h[i]+h[i-1])/d[i-1]+(h[i]+2*h[i-1])/d[i]))
    m.append(d[-1])
    def f(t):
        i = 0
        while i < n-2 and t > x[i+1]: i += 1
        s = (t-x[i])/h[i]; return y[i]*(1+2*s)*(1-s)**2+m[i]*h[i]*s*(1-s)**2+y[i+1]*s*s*(3-2*s)+m[i+1]*h[i]*s*s*(s-1)
    return f
def curve(N, y, limit, a, beta):
    """y(N) between the simulated rates, y=limit+a N^-beta beyond the last one"""
    g = pchip([math.log(q) for q in N], y); return lambda q: g(math.log(q)) if q <= N[-1] else limit+a*q**-beta
ph = lambda x: math.exp(-x*x/2)/math.sqrt(2*math.pi)
def qnorm(u):
    a, b = -9., 9.
    for _ in range(60):
        c = (a+b)/2
        if .5*math.erfc(-c/math.sqrt(2)) < u: a = c
        else: b = c
    return a
# rate factor f^2/|f'| to the power 2/3 as a function of the quantile u
def F(name, u):
    if name == 'linear': x = 2*u/(.5+math.sqrt(.25+2*u)); return (.5+x)**2
    if name == 'exponential': return 1-u
    if name == 'normal': x = abs(qnorm(u)); return ph(x)/max(x, 1e-12)
    if name == 'logistic': q = min(u, 1-u); return q*(1-q)/max(1-2*q, 1e-12)
    if name == 'cauchy': return 1/(2*math.pi*max(abs(math.tan(math.pi*(u-.5))), 1e-12))
    if name == 'beta22':
        a, b = 0., 1.
        for _ in range(50):
            c = (a+b)/2
            if c*c*(3-2*c) < u: a = c
            else: b = c
        return 6*a*a*(1-a)**2/max(abs(1-2*a), 1e-12)
ENDS = {'linear': [.25, 2.25], 'exponential': [1.]}
FLAT = {'normal': (.39894, .39894), 'logistic': (.25, .125), 'cauchy': (1/math.pi, 2/math.pi), 'beta22': (1.5, 12)} # f, |f''|
_grid = {}
def grid(name, K=3000):
    if name not in _grid:
        g = []
        for i in range(K): # quantiles, dense at both ends
            s = (i+.5)/K; u = s**3*(10-15*s+6*s*s); w = 30*s*s*(1-s)**2/K; v = 1-(1-s)**3*(10-15*(1-s)+6*(1-s)**2)
            g.append((F(name, min(max(u, 1e-13), 1-1e-13)), w))
        _grid[name] = g
    return _grid[name]
def expect(name, n, y):
    """n E[y(N)/N]"""
    t = 0
    for q, w in grid(name): N = (n*q)**(2/3); t += w*(y(N)/N if N > 0 else 0)
    return n*t

if __name__ == '__main__':
    E = [r for r in csv.DictReader(open(sys.argv[1])) if float(r['N']) >= .1]; N = [float(r['N']) for r in E]; col = lambda k: [float(r[k]) for r in E]
    kap, b1, b0, q0 = ([float(a) for a in sys.argv[4:8]]+[0.])[:4] if len(sys.argv) > 6 else (.53, .25, .41, 0.)
    x = [-9.]+[math.log(q) for q in N]; gM = pchip(x, [0.]+[math.log(m/q) for m, q in zip(col('M'), N)])  # log(M/N), zero for small N
    M = lambda q: q*math.exp(min(0, gM(max(-9., math.log(q))))) if q <= N[-1] else kap*math.sqrt(q)+b1*math.log(q)+b0
    gV = pchip(x, [1.]+[a/b for a, b in zip(col('V'), N)]); gC = pchip(x, [1.]+[a/b for a, b in zip(col('C'), N)])
    V = lambda q: q*gV(max(-9., math.log(q))) if q <= N[-1] else q*gV(x[-1]); C = lambda q: q*gC(max(-9., math.log(q))) if q <= N[-1] else gC(x[-1])*math.sqrt(N[-1]*q)
    k = [i for i in range(len(N)) if N[i] >= 1]; gE = pchip([math.log(N[i]) for i in k], [col('edge')[i]/math.sqrt(N[i]) for i in k])
    edge = lambda q: math.sqrt(q)*gE(min(max(0., math.log(q)), math.log(N[-1])))
    D = defaultdict(list)
    for fn in sys.argv[2].split('+'):
        for r in csv.DictReader(open(fn)):
            if 'pilot' in r and float(r['pilot']) == 0: D[r['density'], int(r['n'])].append(int(r['occupied']))
            elif 'lo' in r and int(r['lo']) >= 0: D[r['density']+'*', int(r['n'])].append(int(r['lo']))
    out = csv.writer(open(sys.argv[3], 'w', newline='')); out.writerow('density n fits mean se predicted bulk edge z var varse predicted_var zvar'.split())
    print('* = certified fits\ndensity          n   fits     mean (se)      predicted (edge/flat)  obs-pred   z    ratio | var/n (se)    predicted   z'); chi = {}
    for (d, n), m in sorted(D.items()):
        d0 = d.rstrip('*'); R = len(m); mu = sum(m)/R; v = sum((a-mu)**2 for a in m)/(R-1); vs = math.sqrt(max(sum((a-mu)**4 for a in m)/R-v*v, 0)/R); se = math.sqrt(v/R)
        b = expect(d0, n, M); e = sum(edge((n*q)**(2/3)) for q in ENDS.get(d0, [])); f0, f2 = FLAT.get(d0, (0, 1)); e += q0*math.sqrt(n**.8*f0**1.2*f2**-.4); pv = expect(d0, n, V)-expect(d0, n, C)**2/n; z = (mu-b-e)/se; zv = (v-pv)/vs
        print('%-12s %6d %5d %8.2f (%5.2f)   %8.2f (%5.2f)   %7.2f %6.1f  %.4f | %.4f (%.4f)  %.4f %5.1f' % (d, n, R, mu, se, b+e, e, mu-b-e, z, mu/(b+e), v/n, vs/n, pv/n, zv))
        out.writerow([d, n, R]+['%.5g' % q for q in (mu, se, b+e, b, e, z, v, vs, pv, zv)]); c = chi.setdefault('certified' if '*' in d else 'old', [0, 0, 0]); c[0] += z*z; c[1] += zv*zv; c[2] += 1
    print({k: 'mean chi2 %.1f, variance chi2 %.1f, cells %d' % tuple(c) for k, c in chi.items()})
