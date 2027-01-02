"""Numbers for addresses.md. Run: python3 addresses.py (about a minute)."""
import numpy as np
rng = np.random.default_rng(1)
phi = lambda t: t*np.log(t)-t+1

print("A. One spike of height T on base 1 among 2^m places, Poisson counts. Share of the energy that is lost.")
print("   e = relative entropy of the sample / (m log 2), q = the same with chi-square/2")
m = 16
M = 2**m
for T in (1.5, 3, 30, 1000):
    for e in (.25, .5, 1, 2, 4):
        mu = e*m*np.log(2)/phi(T)          # base mean per place
        lost = []
        for _ in range(60):
            N = rng.poisson(mu, M)
            N[0] = rng.poisson(mu*T)
            a = N*np.log(T)
            lost.append(1-1/np.exp(a-a[0]).sum())   # Bayes risk / energy = 1 - E pi_Q
        print(f"   T={T:6} e={e:4} q={mu*(T-1)**2/2/(m*np.log(2)):8.2f} mean count {mu*T:7.2f}  lost {np.mean(lost):.2f}")

print("B. An inequality of Theorem 3, smallest slack on a grid (must be >= 0)")
s = np.inf
for T in np.exp(np.linspace(0.01, 25, 200)):
    a = 1/max(1, np.log(T))
    t = np.exp(np.linspace(-20, np.log(T), 2000))
    f = np.where(abs(t-1) < 1e-3, (t-1)**2/2, phi(t))
    psi = np.where(abs(t-1) < 1e-3, a*(1+a)*(t-1)**2/2, t**(1+a)-(1+a)*t+a)
    s = min(s, ((2*np.e*a*f-psi)/np.maximum(f, 1e-300)/a).min())
print("   2e a phi - psi:", round(s, 3))


def one_coefficient(x, u, tau, reps=400000):
    """E(D 1{D^2>=tau N} - x u)^2 for constant threshold, Poisson counts."""
    a, b = rng.poisson(x*(1+u)/2, reps), rng.poisson(x*(1-u)/2, reps)
    N, D = a+b, a-b
    return np.mean((np.where(D*D >= tau*N, D, 0)-x*u)**2)


print("C. Largest ratio of the risk of one coefficient to the bound without the factor 768")
r = 0
for tau in (1, 2, 5, 10, 20):
    for x in np.exp(np.linspace(-5, 7, 13)):
        for u in (0, .1, .3, .6, 1):
            eps = np.exp(-tau/128) if x >= tau/8 else (2*x/tau)**((tau-1)/2)
            r = max(r, one_coefficient(x, u, tau)/(min((x*u)**2, tau*x)+x*eps))
print("   ", round(r, 2))

print("D. Half of [0,1] is flat, half alternates between 0 and 2g on width l, g^3 = log n/n, mean count of a pair (K/10) log n.")
print("   n^(2/3) * loss on the second half, K=6: floor K log n, crowd floor, thresholds tau_I with A=4,")
print("   and the tree with the largest log likelihood minus 3 per cut. Cuts inside the flat pieces are left out.")


def losses(n, K=6, A=4, price=3):
    g = (np.log(n)/n)**(1/3)
    k = int(np.round(np.log2(20*n*g/(K*np.log(n)))))      # pairs have width 2^-k
    cells = 2**(k-1)
    N = rng.poisson(2*g*n*2.0**-k, cells).astype(float)   # all in the heavy half of each pair
    D = N.copy()
    Z = cells+cells-np.searchsorted(np.sort(N), N/4)      # the flat half has high counts
    en = g*g*2.0**-k                                      # bias of a pair that is not cut
    out = [np.where(c, (N/n-g*2.0**-k)**2*2.0**k, en).sum()
           for c in (N >= K*np.log(n), N >= K*(1+np.log(Z)))]
    tot, j = 0, k
    value, cutloss, energy = np.zeros(cells), np.zeros(cells), en
    while True:                                           # Haar levels from the pairs up to [1/2,1]
        true = g*2.0**(-j/2) if j == k else 0
        full = D*2.0**(j/2)/n
        tau = A*(1+np.maximum(0, np.log(np.maximum(N, 1)*4.0**j*n**(-4/3))))
        tot += ((np.where(D*D >= tau*N, full, 0)-true)**2).sum()
        u = D/np.maximum(N, 1)
        gain = N*((1+u)*np.log1p(np.maximum(u, -1+1e-15))+(1-u)*np.log1p(np.maximum(-u, -1+1e-15)))/2
        v = gain-price+value
        cutloss = np.where(v > 0, (full-true)**2+cutloss, energy)
        value = np.maximum(v, 0)
        if len(N) == 1:
            break
        D, N, j = N[::2]-N[1::2], N[::2]+N[1::2], j-1
        value, cutloss, energy = value[::2]+value[1::2], cutloss[::2]+cutloss[1::2], 2*energy
    return np.array(out+[tot, cutloss[0]])*n**(2/3)


for e in range(4, 11):
    v = np.mean([losses(10**e) for _ in range(5)], 0)
    print(f"   n=1e{e}", np.round(v, 2), " half of (log n)^(2/3) =", round(np.log(10**e)**(2/3)/2, 2))
