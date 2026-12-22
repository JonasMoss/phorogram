"""Tests of the count law. Usage: python analyze.py out_prefix file.csv ...
Writes <out_prefix>_summary.csv and prints extrapolations."""
import csv, math, sys
from summary import I, load
def integ(g, a, c, N=200000):
    h = (c-a)/N; return sum(g(a+(i+.5)*h) for i in range(N))*h
ph = lambda x: math.exp(-x*x/2)/math.sqrt(2*math.pi)
lg = lambda x: 1/(2+2*math.cosh(x))
# J(f) = integral (f|f'|)^(2/3), the known constant of the oracle risk
J = {'linear': integ(lambda x: (.5+x)**(2/3), 0, 1), 'exponential': .75,
     'normal': 2*integ(lambda x: (x*ph(x)**2)**(2/3), 0, 12),
     'logistic': 2*integ(lambda x: (lg(x)**2*math.tanh(x/2))**(2/3), 0, 40),
     'cauchy': 2*integ(lambda s: (2*s/(1-s)/math.pi**2/(1+(s/(1-s))**2)**3)**(2/3)/(1-s)**2, 0, 1),
     'beta22': integ(lambda x: (6*x*(1-x)*abs(6-12*x))**(2/3), 0, 1)}
def moments(m):
    R = len(m); mu = sum(m)/R; v = sum((a-mu)**2 for a in m)/(R-1)
    m4 = sum((a-mu)**4 for a in m)/R
    return R, mu, v, math.sqrt(max(m4-v*v, 0)/R), sum((a-mu)**3 for a in m)/R/v**1.5
def wls(x, y, s):
    w = [1/a**2 for a in s]; W = sum(w); xb = sum(a*b for a, b in zip(w, x))/W; yb = sum(a*b for a, b in zip(w, y))/W
    sx = sum(a*(b-xb)**2 for a, b in zip(w, x)); k = sum(a*(b-xb)*(c-yb) for a, b, c in zip(w, x, y))/sx
    i = yb-k*xb; return i, math.sqrt(1/W+xb*xb/sx), k, sum(a*(c-i-k*b)**2 for a, b, c in zip(w, x, y))
if __name__ == '__main__':
    D = load(sys.argv[2:]); out = csv.writer(open(sys.argv[1]+'_summary.csv', 'w', newline=''))
    out.writerow('density n pilot reps mean se sd kappa_n kappa_se var_over_n var_se skew p1 p2 p3 p4 p5 p_gt10 risk_const risk_se missed_final'.split())
    ser = {}
    for (d, n, b), r in sorted(D.items()):
        R, mu, v, vs, sk = moments([int(a['occupied']) for a in r]); c = n**(2/3)*I[d]; tot = mu*R
        q = [float(a['loss'])*n**(2/3)/J[d] for a in r]; _, lm, lv, _, _ = moments(q)
        p = [sum(int(a[k]) for a in r)/tot for k in ('s1','s2','s3','s4','s5','s10')]
        out.writerow([d, n, b, R]+['%.5g' % z for z in (mu, (v/R)**.5, v**.5, mu/c, (v/R)**.5/c, v/n, vs/n, sk, *p, lm, (lv/R)**.5)]+[sum(int(a['left']) for a in r)])
        ser.setdefault((d, b), []).append((n, mu/c, (v/R)**.5/c, v/n, vs/n, p, lm))
    print('J', {k: round(v, 4) for k, v in J.items()})
    for (d, b), s in ser.items():
        t = [a for a in s if a[0] >= 300]
        if len(t) < 2: continue
        i, e, k, chi = wls([a[0]**(-1/3) for a in t], [a[1] for a in t], [a[2] for a in t])
        print('%-12s pilot %g  kappa extrapolated in n^(-1/3): %.3f (se %.3f) slope %.2f chi2 %.1f on %d df' % (d, b, i, e, k, chi, len(t)-2))
    print('\n     n  pooled kappa_n (chi2, df)   pooled Var/n (se; chi2, df)   p1    p2    p3  p>10')
    for n in sorted({a[0] for (d, b), s in ser.items() if b == 0 for a in s}):
        t = [a for (d, b), s in ser.items() if b == 0 for a in s if a[0] == n]; g = []
        for j, e in ((1, 2), (3, 4)):
            w = [1/a[e]**2 for a in t]; m = sum(x*a[j] for x, a in zip(w, t))/sum(w)
            g += [m, sum(w)**-.5, sum(x*(a[j]-m)**2 for x, a in zip(w, t)), len(t)-1]
        p = [sum(a[5][k] for a in t)/len(t) for k in (0, 1, 2, 5)]
        print('%6d  %.4f %.4f (%5.1f, %d)     %.4f %.4f (%4.1f, %d)     %.3f %.3f %.3f %.3f' % (n, *g, *p))
    print('Borel(1) limit                                                 0.368 0.135 0.075 0.246')
