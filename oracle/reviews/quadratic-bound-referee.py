"""Numerical checks for quadratic-bound-referee.md. Run: python3 quadratic-bound-referee.py"""
import numpy as np
rng = np.random.default_rng(1)

def terms(W, IW, u, i, j):
    h = u[j]-u[i]
    return (W[j]-W[i])**2/h, h**3/12, h/2*(W[i]+W[j])-(IW[j]-IW[i])

def best(W, IW, u, p, q):
    n = len(u); V = np.zeros(n); A = np.zeros(n, int)
    for j in range(1, n):
        N, B, M = terms(W, IW, u, np.arange(j), j)
        s = V[:j]+N+p*B+2*q*M
        A[j] = s.argmin(); V[j] = s[A[j]]
    c = [n-1]
    while c[-1]: c.append(A[c[-1]])
    c = np.array(c[::-1])
    N, B, M = terms(W, IW, u, c[:-1], c[1:])
    return c, B.sum(), M.sum()

def path(T, n, k=8):                      # integral of W on a finer grid
    d = T/n/k
    w = np.r_[0, np.cumsum(rng.normal(0, d**.5, n*k))]
    I = np.r_[0, np.cumsum((w[1:]+w[:-1])/2*d)]
    return np.linspace(0, T, n+1), w[::k], I[::k]

# (1) drift, and (2) the scale step
bad = badscale = 0
for _ in range(300):
    u, W, I = path(8., 96)
    p, q, b = rng.uniform(.6, 1.6), rng.uniform(-.25, .25), rng.uniform(-.3, .3)
    c1 = best(W+b*u**2/2, I+b*u**3/6, u, p, q)[0]
    c2 = best(W, I, u, p+2*q*b-b*b, q-b)[0]
    bad += not np.array_equal(c1, c2)
    a = rng.uniform(.75, 1.25); l = a**(-2/3)
    c, B, M = best(W, I, u, a*a, 0)
    d, Bt, Mt = best(W/l**.5, I/l**1.5, u/l, 1, 0)
    badscale += not (np.array_equal(c, d) and np.isclose(a*B+M, (Bt+Mt)/a))
print("identity (1) failures", bad, " scale failures", badscale, "of 300")

# E[Phi W(T)] = 0, and the size of E[M W(T/2)]
r = []
for _ in range(6000):
    u, W, I = path(8., 64, 4)
    _, B, M = best(W, I, u, 1.05, .05)
    r.append((B*W[-1], M*W[-1], M*W[32]))
r = np.array(r)
print("E[BW(T)], E[MW(T)], E[MW(T/2)]", r.mean(0).round(3), "+-", (r.std(0)/len(r)**.5).round(3))

# Lemma 2: gain of four pieces, for p >= 0.45, |q| <= 0.3, O = h^2/100
lo, hi = 7/32, 9/32
print("Lemma 2 margin/h^3", .45*(1-2*lo**3-2*hi**3)/12-4/lo*1e-4-4*.3*1e-2)

# First comparison, a cut in a well: 16/(2+s)+s^3/64-1/6
s = np.linspace(0, 50, 500001)
print("well case, least value", (16/(2+s)+s**3/64-1/6).min())

# Second comparison: gain from replacing n_1..n_k by 0, divided by h(v_1+v_k)
h = 1e-3; L = 10/h; tau = 1e-5; eta = 1e-6; worst = 9; wtr = 0
for _ in range(200000):
    k = rng.integers(1, 6)
    n = np.sort(rng.uniform(-tau, tau, k)*10**rng.uniform(-4, 0))
    v = L*abs(n)*10**rng.uniform(0, 1.5, k)
    l, rr = -1-rng.uniform(-tau, .04), 1+rng.uniform(-tau, .04)
    A, C = rng.uniform(h/4, 2*h, 2)
    x = np.r_[l, n, rr]; w = np.r_[A, -v, C]; d = np.diff(x)
    p = 1+rng.uniform(-3, 3)*eta
    old = (np.diff(w)**2/d+p*d**3/12).sum(); tr = (d*(w[1:]+w[:-1])/2).sum()
    new = A*A/-l+C*C/rr+p*(-l**3+rr**3)/12; tr2 = (-l*A+rr*C)/2
    vv = v[0]+v[-1]
    worst = min(worst, (old-new-2*eta*abs(tr-tr2))/(h*vv)); 
print("second comparison, least gain/(h(v1+vk))", worst)
