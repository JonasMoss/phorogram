"""The middle rule: harmonics against their asymptotics, and the exact variance identity (greedy-wave.md, Theorems 2 and 3).

Output: greedy-wave.txt. Needs mpmath.
"""
from mpmath import mp, mpf, erf, exp, sqrt, pi, log, gamma, nstr
mp.dps = 190
phi = lambda t: exp(-t*t/2)/sqrt(2*pi)


def rec(l, k=300):
    """Loss C, noise part N and tie term J, per length, by the recursion from l/2^k."""
    x = l/mpf(2)**k
    C, N, J = 1/x + x*x/12, 1/x, mpf(0)
    for _ in range(k):
        x = 2*x
        t = x**mpf(1.5)/4
        p, d = erf(t/sqrt(2)), 2*t*phi(t)
        J = p*J + t*phi(t)*(2/x + x*x/48 - C)
        N = (1 - p)/x + p*N - d/x
        C = (1 - p)*(1/x + x*x/12) + p*C - d/x
    return C, N, J


M = 200
v = [rec(64*mpf(2)**(mpf(i)/M)) for i in range(M)]
co = lambda k, j: sum(v[i][j]*mp.expjpi(-mpf(2)*k*i/M) for i in range(M))/M
print("harmonic k, amplitude 2|P_k|, size of the main term, ratio of P_k to the main term")
for k in (1, 2, 3, 5, 10, 20, 40, 80):
    w = (mpf(1)/2 - 2j*pi*k/log(2))/3
    main = mpf(32)**w*gamma(w)/(18*sqrt(2*pi)*log(2))
    print(k, nstr(2*abs(co(k, 0)), 5), nstr(2*abs(main), 5), nstr(co(k, 0)/main, 4))
print("variance identity: l, C, N, J, (2C-lC')/3, N+J")
for l in (1, 2, 3, 5, 20, 27):
    l, h = mpf(l), mpf(10)**-40
    C, N, J = rec(l)
    dC = (rec(l*(1 + h))[0] - rec(l*(1 - h))[0])/(2*h)
    print(nstr(l, 3), *(nstr(x, 6) for x in (C, N, J)), nstr((2*C - dC)/3, 20), nstr(N + J, 20))
print("means over the phase and first coefficients (e^{-2 pi i s}) of C, N, J")
print(*(nstr(co(0, j).real, 6) for j in range(3)), *(nstr(co(1, j)*10**6, 5) for j in range(3)))
c = co(1, 0)*(mpf(2)/3 - 2j*pi/(3*log(2)))
print("(2/3-2 pi i/(3 log 2)) P_1, and N_1+J_1, in 1e-6:", nstr(c*10**6, 8), nstr((co(1, 1) + co(1, 2))*10**6, 8))
