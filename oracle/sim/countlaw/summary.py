"""Summarize countlaw.exe output. Usage: python summary.py file.csv ...
kappa_n = mean occupied / (n^(2/3) I(f)), I(f) = integral (f|f'|)^(1/3)."""
import csv, math, sys
from collections import defaultdict
def beta(a, b): return math.gamma(a)*math.gamma(b)/math.gamma(a+b)
def mid(g, N=40000):
    # midpoint rule after a substitution flat at both endpoints of (0,1)
    t = 0
    for i in range(N):
        s = (i+.5)/N; t += g(s**3*(10-15*s+6*s*s))*30*s*s*(1-s)**2
    return t/N
I = {'linear': .75*(1.5**(4/3)-.5**(4/3)),
     'normal': (2*math.pi)**(-1/3)*3**(2/3)*math.gamma(2/3),
     'exponential': 1.5,
     # E|f'/f^2|^(1/3) in quantile coordinates
     'logistic': 2**(-1/3)*beta(2/3, 2/3),
     'cauchy': 2*mid(lambda u: abs(2*math.pi*math.tan(math.pi*u/2))**(1/3)/2),
     'beta22': 2*mid(lambda u: (36*(u/2)*(1-u/2)*(1-u))**(1/3)/2)}
def load(files):
    d = defaultdict(list)
    for fn in files:
        for r in csv.DictReader(open(fn)):
            d[r['density'], int(r['n']), float(r['pilot'])].append(r)
    return d
if __name__ == '__main__':
    print({k: round(v, 4) for k, v in I.items()})
    print('%-12s %6s %5s %5s %9s %7s %8s | %7s %7s %7s | %6s %6s %6s %6s | %6s %6s' % (
        'density','n','pilot','reps','mean','se','sd','kappa_n','se','Var/n','p1','p2','p3','p>10','skew','empty'))
    for (d, n, b), r in sorted(load(sys.argv[1:]).items()):
        m = [int(a['occupied']) for a in r]; R = len(m); mu = sum(m)/R
        v = sum((a-mu)**2 for a in m)/(R-1); sk = sum((a-mu)**3 for a in m)/R/v**1.5
        c = n**(2/3)*I[d]; p = [sum(int(a[k]) for a in r)/sum(m) for k in ('s1','s2','s3','s10')]
        print('%-12s %6d %5g %5d %9.2f %7.3f %8.2f | %7.4f %7.4f %7.4f | %6.4f %6.4f %6.4f %6.4f | %6.2f %6.3f' % (
            d,n,b,R,mu,(v/R)**.5,v**.5,mu/c,(v/R)**.5/c,v/n,*p,sk,sum(int(a['empty']) for a in r)/R))
