# Brute force check of level.cpp on tiny cases, straight from the definitions in lean/PhiFinite/LevelDefs.lean
# (without the tax): all pairs of outer knots, lev_u from the inequalities, the integral over u by a sum
# over the jumps, and G_c by complete solutions. Usage: check_level.py R T e file
import sys
import numpy as np
R, T = int(sys.argv[1]), int(sys.argv[2]); e = float(sys.argv[3])
L = open(sys.argv[4]).read().split('\n'); W = np.array(L[0].split(), float); M = R * T; h = 1 / R; sd = h**.5
idx = np.arange(M + 1); LL = (idx[None, :] - idx[:, None]) * h
with np.errstate(all='ignore'): C = np.where(LL > 0, LL**3 / 12 + ((W[None, :] - W[:, None])**2 + e * h) / LL, np.inf)
def table(ok):
    V = np.full(M + 1, np.inf); V[0] = 0
    for j in range(1, M + 1):
        if ok[j]: V[j] = (V[:j] + C[:j, j]).min()
    U = np.full(M + 1, np.inf); U[M] = 0
    for i in range(M - 1, -1, -1):
        if ok[i]: U[i] = (U[i+1:] + C[i, i+1:]).min()
    return V, U
tab = {}; worst = [0] * 6; n = pos = 0
for S in (0, 1):
    ok = np.ones(M + 1, bool); ok[1::2] = not S; tab[S] = (ok,) + table(ok)
for l in L[1:]:
    if not l: continue
    S, N, a = map(int, l.split()[:3]); ac, G, *J8 = map(float, l.split()[3:]); b = a + N
    ok, F, B = tab[S]; o = ok.copy(); o[a+1:b] = False; ref = table(o)[0][M]
    o = ok.copy(); o[a+1:b:2] = not (S == 0) ; other = table(o)[0][M]
    worst[0] = max(worst[0], abs(ac - ref)); worst[1] = max(worst[1], abs(G - abs(other - F[M])))
    for sg in (1, -1):
        X = [sg * (W[a+t] - W[a]) for t in range(N)]; pl = int(np.argmax(X)); H = X[pl]
        for me in range(4):
            lm = [2 * sd, .1, .2, .4][me]; p = a if me else a + pl
            y = W[a] if me else W[a] + sg * H; lines = []
            for i in range(a + 1):
                for j in range(b, M + 1):
                    l1, l2 = (p - i) * h, (j - p) * h
                    if ok[i] and ok[j] and l1 >= lm - 1e-12 and l2 >= lm - 1e-12:
                        k = sg * ((W[j] - y) / l2 - (y - W[i]) / l1)
                        cost = F[i] + B[j] + (l1**3 + l2**3) / 12 + ((y - W[i])**2 + e * h) / l1 + ((W[j] - y)**2 + e * h) / l2
                        if k > 0: lines.append((k, cost))
            J = 0
            if lines and me == 0 and H > 0:
                k, co = min(lines, key=lambda t: t[1]); J = k if co < ac else 0
            if lines and me and H > 0:
                # lev_u jumps only at the kinks. For u in [k_{m-1}, k_m) test lev_u < H: some line with a kink
                # above u is at H under a_c and under all lines with a kink at most u
                k, al = np.array(sorted(lines)).T; low = 0
                for m in range(len(k)):
                    lx = al - 2 * k * H
                    if lx[m:].min() < min(ac, lx[:m].min() if m else np.inf): J += k[m] - low
                    low = k[m]
            r = J8[2 * me + (sg < 0)]; worst[2 + me] = max(worst[2 + me], abs(J - r)); n += 1; pos += J > 0
print('R %d T %d e %g: %d values, %d with J > 0. Largest differences: a_c %.1e, G %.1e, J of versions 0 to 3 %.1e %.1e %.1e %.1e' % ((R, T, e, n, pos) + tuple(worst)))
