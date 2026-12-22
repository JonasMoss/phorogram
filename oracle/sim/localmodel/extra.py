"""Checks around V(N): cutoff of the covariance sum, a second estimator, covariance with the number of points,
and the law of the share of bins with one observation. Usage: python extra.py folder"""
import math, sys
from estimate import read, msd
D = read(sys.argv[1])
print('       N   V/N with covariances up to distance 1, 2, 3, 4, 5 (se)                                | Var(count in middle)/(N L) | C/M (se), scaling predicts 1/3 | share of one (se)')
P = []
for N in sorted(D):
    if N < 1: continue
    w = list(D[N].values()); R = len(w); nc = len(w[0][0]); a, b = 6, nc-6; T = nc/2; L = (b-a)/2
    mu = [sum(q[0][i] for q in w)/R for i in range(nc)]; Z = [[q[0][i]-mu[i] for i in range(a, b)] for q in w]; out = []
    for lag in (1, 2, 3, 4, 5):
        K = 2*lag; acc = [2*(sum(z*z for z in Q)/len(Q)+2*sum(sum(Q[i]*Q[i+k] for i in range(len(Q)-k))/(len(Q)-k) for k in range(1, K+1)))/N for Q in Z]
        m, s = msd(acc); out.append('%.4f(%.4f)' % (m, s/math.sqrt(R)))
    t = [sum(Q) for Q in Z]; m, s = msd([v*v for v in t]); mid = '%.4f(%.4f)' % (m/N/L, s/math.sqrt(R)/N/L)
    M = sum(mu[a:b])/L; full = [sum(q[0]) for q in w]; mf = sum(full)/R; mp = sum(q[4] for q in w)/R
    m, s = msd([(x-mf)*(q[4]-mp)/T/M for x, q in zip(full, w)]); c = '%.3f(%.3f)' % (m, s/math.sqrt(R))
    s1 = [sum(q[1][a:b]) for q in w]; tt = [sum(q[0][a:b]) for q in w]; p = sum(s1)/sum(tt); pe = msd([y-p*x for x, y in zip(tt, s1)])[1]/(sum(tt)/R)/math.sqrt(R); P.append((N, p, pe))
    print('%8g   %s | %s | %s | %.4f(%.4f)' % (N, ' '.join(out), mid, c, p, pe))
print('1/e - share, and its local exponent'); e = math.exp(-1)
for (N, p, s), nx in zip(P, P[1:]+[None]):
    d = e-p; ex = '' if not nx or d <= 0 or e-nx[1] <= 0 else ' exponent to next rate %.2f' % (math.log(d/(e-nx[1]))/math.log(nx[0]/N)); print('%8g  %+.4f (%.4f)  times N^1/3 %+.3f%s' % (N, d, s, d*N**(1/3), ex))
from fit import lsq
print('share = limit + a N^-b + c N^-2b, limit free, rates from 10 / from 30')
for lo in (10, 30):
    Q = [q for q in P if q[0] >= lo]
    for b in (1/4, 1/3, 1/2):
        X = [[1, N**-b, N**-(2*b)] for N, _, _ in Q]; y = [q[1] for q in Q]; s = [q[2] for q in Q]; c, x = lsq(X, y, s)
        A = [[sum(r[i]*r[j]/t**2 for r, t in zip(X, s)) for j in range(3)] for i in range(3)]; from fit import solve; se = math.sqrt(solve(A, [1, 0, 0])[0])
        c0, x0 = lsq([r[1:] for r in X], [v-math.exp(-1) for v in y], s); print('  from %g, b=%.2f: limit %.4f (%.4f), chi2 %.1f on %d; with limit 1/e: a %.3f c %.3f chi2 %.1f on %d' % (lo, b, c[0], se, x, len(Q)-3, c0[0], c0[1], x0, len(Q)-2))
