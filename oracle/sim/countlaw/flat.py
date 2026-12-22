"""Occupied counts when f' = 0 almost everywhere (exact ties between minimizers).
1. Uniform: the largest zero-loss count is one plus the number of interior t with
   P_n([0,t)) = t. Exact mean: sum_{k=1}^n P(Bin(n,k/n)=k) ~ sqrt(pi n/2).
2. Step density 1/2 on [0,1/2), 3/2 on [1/2,1]: exact shortest path over a grid,
   all observations (both sides) and the jump. Reports the smallest count within
   a tiny tolerance of the optimum, and counts the free crossings of its chords."""
import math, random
def exact(n):
    t = 1.0
    for k in range(1, n):
        t += math.exp(math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)+k*math.log(k/n)+(n-k)*math.log(1-k/n))
    return t
def crossings(x, a, b):
    """bins after splitting [a,b) at every meeting of the empirical CDF and its chord"""
    y = sorted((v-a)/(b-a) for v in x if a <= v < b); N = len(y)
    return (N > 0) + sum(y[k-1] < k/N <= y[k] for k in range(1, N))
random.seed(5)
print('uniform     n   exact mean  simulated (se)   sqrt(pi n/2)')
for n, R in ((100, 4000), (1000, 1000), (10000, 150)):
    m = [crossings([random.random() for _ in range(n)], 0, 1) for _ in range(R)]
    mu = sum(m)/R; s = (sum((a-mu)**2 for a in m)/(R-1)/R)**.5
    print('%13d %11.2f %9.2f (%.2f) %12.2f' % (n, exact(n), mu, s, math.sqrt(math.pi*n/2)))
F = lambda t: .5*t if t < .5 else .25+1.5*(t-.5)
G = lambda t: .25*t if t < .5 else .125+2.25*(t-.5)
def step(n, grid=300):
    x = sorted(.5*random.random() if random.random() < .25 else .5+.5*random.random() for _ in range(n))
    c = {(j/grid, sum(v < j/grid for v in x)) for j in range(grid+1)} | {(.5, sum(v < .5 for v in x))}
    for i, v in enumerate(x): c |= {(v, i), (v, i+1)}
    c = sorted(c); V = [0.]+[1e9]*(len(c)-1); P = [0]*len(c); pen = 1e-9
    f = [F(t) for t, _ in c]; g = [G(t) for t, _ in c]
    for j in range(1, len(c)):
        tj, kj = c[j]; fj, gj = f[j], g[j]; best = 1e9; q = 0
        for i in range(j):
            h = tj-c[i][0]
            if h <= 0: continue
            p = (kj-c[i][1])/n
            w = V[i]+gj-g[i]-2*p*(fj-f[i])/h+p*p/h+pen
            if w < best: best = w; q = i
        V[j] = best; P[j] = q
    k = [len(c)-1]
    while k[-1]: k.append(P[k[-1]])
    k = [c[i] for i in k[::-1]]
    small = sum(b[1] > a[1] for a, b in zip(k, k[1:]))
    big = sum(crossings(x, a[0], b[0]) for a, b in zip(k, k[1:]))
    return small, big, min(abs(t-.5) for t, _ in k)
print('step        n  reps  smallest  with free crossings  sqrt(pi n/2) sum sqrt(p)  n*|knot-jump|')
for n, R in ((50, 60), (100, 40), (200, 20)):
    r = [step(n) for _ in range(R)]; a = [sum(z[i] for z in r)/R for i in range(3)]
    print('%13d %5d %9.2f %20.2f %24.2f %14.2f' % (n, R, a[0], a[1], math.sqrt(math.pi*n/2)*(.5+math.sqrt(.75)), n*a[2]))
