"""A density with a flat half, G=n^(1/5) cells, nb^3=log n: the pilot cuts on the flat part, the oracle does not."""
import numpy as np
rng = np.random.default_rng(3)
def fit(N, g):                                   # exact minimizer, knots as a mask
    G = len(N); S = np.r_[0, np.cumsum(N)]; A = np.r_[0, np.cumsum(g)]
    V = np.zeros(G+1); P = np.zeros(G+1, int)
    for j in range(1, G+1):
        i = np.arange(j); s = S[j]-S[i]; h = s*G/(j-i)
        c = V[i]+h*s-2*h*(A[j]-A[i]); P[j] = c.argmin(); V[j] = c.min()
    K = np.zeros(G+1, bool); j = G
    while j: K[j] = True; j = P[j]
    return K
def cdf(x): y = np.maximum(x-.5, 0); return (x+y**2)/1.25     # f = 0.8 on [0,1/2], then slope 1.6
for n in (1e6, 1e9, 1e12, 1e14):
    G = int(n**.2); b = (np.log(n)/n)**(1/3); sub = int(np.ceil(8/(G*b))); m = G*sub
    p = np.diff(cdf(np.arange(m+1)/m)); p /= p.sum(); q = p.reshape(G, sub).sum(1); out = []
    for _ in range(20):
        N = rng.multinomial(int(n), p)/n
        w = np.exp(-.5*(np.pi*np.arange(m+1)*b)**2)           # reflected Gaussian smoothing
        g = np.fft.irfft(np.fft.rfft(np.r_[N, N[::-1]])*w, 2*m)[:m]
        N = N.reshape(G, sub).sum(1); K0 = fit(N, q); K = fit(N, g.reshape(G, sub).sum(1)); h = G//2
        out.append((K0[1:h].mean(), K[1:h].mean(), K.sum()/K0.sum()))
    print("n=%.0e G=%3d bG=%.3f  flat grid points that are knots: oracle %.2f pilot %.2f  ratio of counts %.2f" % (n, G, b*G, *np.mean(out, 0)))
