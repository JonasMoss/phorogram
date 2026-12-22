"""M(N), V(N), covariances, edge excess and bin contents from local.exe output.
Usage: python estimate.py folder out.csv [cutoff of the covariance sum, default 3]      (files n<rate>_<chunk>_cells.csv and _x.csv)
Middle part: left knots at least <margin> units from both ends."""
import csv, glob, math, os, re, sys
def read(folder):
    D = {}
    for fn in sorted(glob.glob(os.path.join(folder, 'n*_cells.csv'))):
        N = float(re.match(r'n([\d.]+)_', os.path.basename(fn)).group(1)); d = D.setdefault(N, {})
        with open(fn) as fh:
            r = csv.reader(fh); h = next(r); nc = sum(a[0] == 'c' for a in h); i = h.index('c0')
            for q in r:
                if len(q) < i+2*nc or int(q[2]) < 0: continue        # truncated or unsolved
                d[int(q[0])] = ([int(a) for a in q[i:i+nc]], [int(a) for a in q[i+nc:i+2*nc]], int(q[2]) != int(q[3]), int(q[9]), int(q[1]))
    return D
def mean(z): return sum(z)/len(z)
def msd(z): m = mean(z); return m, math.sqrt(sum((a-m)**2 for a in z)/(len(z)-1))
def stats(d, N, margin, lag):
    R = len(d); w = list(d.values()); nc = len(w[0][0]); a = int(2*margin); b = nc-a; L = (b-a)/2
    out = {'N': N, 'windows': R, 'length': R*L, 'open': sum(q[2] for q in w), 'deficit': sum(q[3] for q in w)}
    tot = [sum(q[0][a:b])/L for q in w]; m, s = msd(tot); out['M'] = m; out['Mse'] = s/math.sqrt(R)
    s1 = [sum(q[1][a:b])/L for q in w]; p = mean(s1)/m; out['p1'] = p
    out['p1se'] = msd([y-p*x for x, y in zip(tot, s1)])[1]/m/math.sqrt(R)
    full = [sum(q[0]) for q in w]; T = nc/2                             # total = M T + 2 edge
    e = [(x-T*y)/2 for x, y in zip(full, tot)]; out['edge'], s = msd(e); out['edgese'] = s/math.sqrt(R)
    pts = [q[4]/T for q in w]; mp = mean(pts); out['C'] = sum((x/T-mean(full)/T)*(y-mp) for x, y in zip(full, pts))/(R-1)*T # per unit length
    # covariance of half-unit cells, one value of the long-run variance per window
    mu = [mean([q[0][i] for q in w]) for i in range(nc)]; K = int(2*lag); acc = []; cov = [0.]*(K+1)
    for q in w:
        z = [q[0][i]-mu[i] for i in range(nc)]; c = [sum(z[i]*z[i+k] for i in range(a, b-k))/(b-a-k) for k in range(K+1)]
        for k in range(K+1): cov[k] += c[k]/R
        acc.append(2*(c[0]+2*sum(c[1:])))
    f = R/(R-1); out['V'] = mean(acc)*f; out['Vse'] = msd(acc)[1]/math.sqrt(R); out['cov'] = [2*c*f for c in cov]
    return out
if __name__ == '__main__':
    D = read(sys.argv[1]); w = csv.writer(open(sys.argv[2], 'w', newline=''))
    w.writerow('N windows length open deficit M Mse V Vse edge edgese p1 p1se C'.split())
    print('       N windows open S-m   M/sqrtN (se)       V/N (se)          edge/sqrtN (se)   p1 (se)')
    prev = None
    for N in sorted(D):
        o = stats(D[N], N, 3 if N >= 1 else 10, (float(sys.argv[3]) if len(sys.argv) > 3 else 3) if N >= 1 else 8); r = math.sqrt(N)
        w.writerow([N, o['windows'], o['length'], o['open'], o['deficit']]+['%.7g' % o[k] for k in 'M Mse V Vse edge edgese p1 p1se C'.split()])
        print('%8g %6d %3d %3d   %.4f (%.4f)   %.4f (%.4f)   %.4f (%.4f)   %.4f (%.4f)' % (N, o['windows'], o['open'], o['deficit'], o['M']/r, o['Mse']/r, o['V']/N, o['Vse']/N, o['edge']/r, o['edgese']/r, o['p1'], o['p1se']))
        print('          correlation at distance 0.5, 1, ...:', ' '.join('%.3f' % (c/o['cov'][0]) for c in o['cov'][1:]))
        if prev and N >= 3:
            a, b = D[prev], D[N]; k = [i for i in a if i in b]; f = lambda q, n: sum(q[0][6:-6])/(len(q[0])/2-6)/math.sqrt(n)
            m, s = msd([f(b[i], N)-f(a[i], prev) for i in k]); print('          coupled change of M/sqrtN from %g: %.4f (%.4f), %d pairs' % (prev, m, s/math.sqrt(len(k)), len(k)))
        prev = N
