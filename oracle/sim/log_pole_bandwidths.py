"""One bandwidth at a logarithmic pole. By an AI agent. No human has read this.

f is reflected at both ends, the kernel is Gaussian, and the mean loss is exact up to the grid of 2^21 cells. Prints the local exponents and the loss over the expected order."""
import numpy as np
from scipy.fft import dct


def logpoles():
    "f = (1 + log 1/x)^g / Z on [0,1]. One bandwidth should give n^(-1/2) (log n)^(g-1). The last column is the loss times n^(1/2) over (1 + log 1/h)^(g-1)"
    from scipy.special import gamma, gammaincc
    N = 2**21; K = N // 4; k = np.arange(1, K); n = 10.**np.arange(3, 8); H = np.geomspace(2e-5, .3, 50)
    for g in (.5, 1, 2):
        Q = lambda a, y: np.e * gamma(a + 1) * gammaincc(a + 1, y); x = np.arange(N + 1) / N; F = np.r_[0, Q(g, 1 - np.log(x[1:]))] / Q(g, 1); f2 = Q(2 * g, 1) / Q(g, 1)**2; A2 = (dct(np.diff(F), type=2)[1:K] / np.sqrt(2) / np.sinc(k / (2 * N)))**2
        L = np.array([((1 - np.exp(-(np.pi * k * h)**2 / 2))**2) @ A2 + f2 - 1 - A2.sum() + 1 / (2 * np.sqrt(np.pi) * h * n) for h in H]); h = H[L.argmin(0)]; L = L.min(0)
        print('g =', g, 'exponents', (-np.diff(np.log10(L))).round(3), (L * np.sqrt(n) * (1 - np.log(h))**(1 - g)).round(3))


if __name__ == '__main__': logpoles()
