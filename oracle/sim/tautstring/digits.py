"""Search for the coefficients in oracle/lean/TautRange/Coef.lean.

A sum P(t,z) = sum_j c_j exp(-j z/2 - j^2 t/8) at z = x - W(t) is a martingale. On the parabola
z = -t^2 it is F(t) = sum_j c_j exp(j t^2/2 - j^2 t/8). At time T and height y above the parabola it is
sum_j c_j g_j q^j with q = exp(-y/2) and g_j = exp(j T^2/2 - j^2 T/8).

  upper: F >= 1 on [0,T] and sum_j c_j g_j q^(j-1) >= q^(8T-1) on [0,1]
  lower: F <= 1 on [0,T] and sum_j c_j g_j q^(j-1) <= 0 on [0,1]

Then p(q) = sum_j c_j q^j at q = exp(-x/2) bounds the chance that W reaches x + s^2. For each window
of q one linear program makes the integral of the bound small or large. The search uses floating
point numbers and proves nothing. Lean tests the rounded coefficients (TautRange/CertUp, CertLow).

    python3 digits.py upper     up1..up4, about a minute
    python3 digits.py lower     low1, low2 before the change of sign, about a minute
"""
import sys
from fractions import Fraction as Fr
import numpy as np, mpmath as mp
from scipy.optimize import linprog

# side, number of terms, 2T, windows, margin, cap on the coefficients, cap on the coordinates,
# factors that repair small violations between the grid points
SETTINGS = {
    'upper': (1, 25, 3, '999/1000,21/25,7/10,1/2,0', 2e-5, 1e10, 3, [0, 0, 0, 1.6e-4]),
    'lower': (-1, 28, 4, '1,4/5,1/5', 3e-5, 3e10, 2, [0, -2.4e-5]),
}


def search(side, J, T2, windows, margin, cap, box, repair):
    mp.mp.dps = 60
    N = range(1, J + 1)
    T = mp.mpf(T2) / 2
    wq = [Fr(s) for s in windows.split(',')]
    g = [mp.exp(mp.mpf(j)*T*T/2 - mp.mpf(j*j)*T/8) for j in N]
    boundary = lambda t: [mp.exp(mp.mpf(j)*t*t/2 - mp.mpf(j*j)*t/8) for j in N]
    end = lambda q: [g[j-1]*q**(j-1) for j in N]
    cheb = lambda n, a, b: [a + (b-a)*(1 - mp.cos(mp.pi*k/n))/2 for k in range(n+1)]
    # an orthogonal basis, since the exponentials are almost dependent
    rows = [boundary(t) for t in cheb(3*J, mp.mpf(0), T)] + [end(q) for q in cheb(J, mp.mpf(0), mp.mpf(1))]
    cols = [list(c) for c in zip(*rows)]
    R = [[mp.mpf(i == j) for i in range(J)] for j in range(J)]
    for j in range(J):
        for _ in range(2):
            for k in range(j):
                d = mp.fdot(cols[j], cols[k])/20
                cols[j] = [u - d*v for u, v in zip(cols[j], cols[k])]
                R[j] = [u - d*v for u, v in zip(R[j], R[k])]
        n = mp.sqrt(mp.fdot(cols[j], cols[j])/20)
        cols[j] = [u/n for u in cols[j]]
        R[j] = [u/n for u in R[j]]
    mp.mp.dps = 40
    values = lambda rs: np.array([[float(mp.fdot(R[j], r)) for j in range(J)] for r in rs])
    qq = cheb(600, mp.mpf(0), mp.mpf(1))
    B = values([boundary(t) for t in cheb(1200, mp.mpf(0), T)])
    C = values([end(q) for q in qq])
    rq = np.array([float(q)**(4*T2 - 1) for q in qq])
    caps = np.array([min(box, cap/float(max(abs(v) for v in R[j]))) for j in range(J)])
    total = 2*(1/wq[0] - 1) if side > 0 else Fr(0)      # psi <= 1 for q > 999/1000
    out = []
    for i, (hi, lo) in enumerate(zip(wq, wq[1:])):
        a, b = mp.mpf(float(max(lo, Fr(1, 20)))), mp.mpf(float(hi))
        q = [a + (b - a)*k/40 for k in range(41)]
        E = values([[u**j for j in N] for u in q])
        qf = np.array([float(u) for u in q])
        xs = -2*np.log(qf)
        weight = np.maximum(1 - np.exp(-(8/3)*xs*np.sqrt(xs/3)), .02)/qf
        rhs = np.concatenate([-side - margin + 0*B[:, 0], (-rq if side > 0 else 0*rq) - margin])
        r = linprog(side*(weight@E), A_ub=-side*np.vstack([B, C]), b_ub=rhs,
                    bounds=list(zip(-caps, caps)), method='highs',
                    options=dict(primal_feasibility_tolerance=1e-8, dual_feasibility_tolerance=1e-8))
        c = [int(mp.nint(10**9*mp.fsum(mp.mpf(float(r.x[j]))*R[j][k] for j in range(J)))) for k in range(J)]
        c = [round(v*(1 + repair[i])) for v in c]
        f = [Fr(v, 10**9) for v in c]
        P = {}                                           # (2p - p^2)/q
        for k, u in enumerate(f):
            P[k] = P.get(k, 0) + 2*u
            for l, v in enumerate(f):
                P[k+l+1] = P.get(k+l+1, 0) - u*v
        total += 2*sum(v*(hi**(k+1) - lo**(k+1))/(k+1) for k, v in P.items())
        out.append(c)
        print(f'q from {lo} to {hi}:', c, flush=True)
    print('bound for the mean of max(W(t) - t^2):', float(total), ' for G:', float(total)*4**(2/3)/3)
    return out


if __name__ == '__main__':
    search(*SETTINGS[sys.argv[1]])
