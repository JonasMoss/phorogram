"""Constant of the oracle that may only use one fixed pattern (p_1,...,p_k). No simulation.

Cutting a cell of width h into pieces p_i h saves h^3(1-sum p_i^3)/12 of bias and adds a
chi^2_{k-1} variable that is independent of everything inside the pieces, so
    G(h) = (h^3 (1-sum p_i^3)/12 - chi^2_{k-1} + sum_i G_i(p_i h))^+
with independent terms. The rest is as in one_fraction.py.

    python3 patterns.py          the tables in patterns.txt (about a minute)
"""
import math, sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from numpy.fft import rfft, irfft
from one_fraction import chi_cells, fast_len, HMIN

class Solver:
    def __init__(self, d, p, chi_top=60.):
        self.d, self.p, self.cache = d, p, {}
        c = chi_cells(d, int(chi_top/d)); k = len(p)-1
        n = fast_len(k*len(c)); x = np.maximum(irfft(rfft(c, n)**k, n), 0)
        self.chi = x[:int((chi_top+10*k)/d)] if k > 1 else c
        self.bias = (1-sum(q**3 for q in p))/12
    def law(self, h):
        key = round(np.log(h)*1e9)
        if key in self.cache: return self.cache[key]
        if h < HMIN: r = (0., np.array([1.]))
        else:
            gs = [self.law(q*h)[1] for q in self.p]; nc = len(self.chi)
            m = sum(map(len, gs))-len(gs)+nc; n = fast_len(m)
            f = rfft(self.chi[::-1], n)
            for g in gs: f = f*rfft(g, n)
            y = irfft(f, n)[:m]
            s = self.bias*h**3/self.d; i = int(np.floor(s)); u = s-i
            z = np.zeros(m+1); z[:-1] += (1-u)*y; z[1:] += u*y
            pos = np.arange(m+1)-(nc-1)+i; neg = pos <= 0
            g = np.zeros(max(pos[-1], 0)+1); g[0] = z[neg].sum(); g[pos[~neg]] = z[~neg]
            c = np.cumsum(g[::-1])[::-1]; g = g[:max(1, np.searchsorted(-c, -1e-14))]
            r = ((np.arange(len(g))*g).sum()*self.d, g)
        self.cache[key] = r
        return r
    def cost(self, h): return (h**3/12+1-self.law(h)[0])/h

def constant(p, d=.005, top=10., nodes=16):
    # mean over a period in the lattice case
    x, w = np.polynomial.legendre.leggauss(nodes); tot = 0
    for a in sorted(set(p)):
        l = -math.log(a)
        for xi, wi in zip(x, w):
            tot += p.count(a)*a*l*wi/2*Solver(d, p).cost(top*math.exp(-l*(1+xi)/2))
    return tot/-sum(a*math.log(a) for a in p)

def profile(p, b, d=.005, low=8., n=96):
    """P at n phases of the period log b, for pieces p_i = b^(-a_i). For h >= low the sum
    sum_i p_i sum_{j=1}^{a_i} g(log h - j log b) does not change when h grows by b, so its
    value divided by sum_i p_i a_i is the profile (the lattice form of Proposition 2)."""
    a = [round(-math.log(q)/math.log(b)) for q in p]; out = []
    for t in range(n):
        s = Solver(d, p); h = low*b**(t/n)
        g = [s.cost(h*b**-j) for j in range(1, max(a)+1)]
        out.append(sum(q*sum(g[:i]) for q, i in zip(p, a))/sum(q*i for q, i in zip(p, a)))
    return np.array(out)

def swing(y, b, al, c):
    """relative range of the leading risk for the density al+c x: (max-min)/(max+min)"""
    x = (np.arange(4000)+.5)/4000; f = al+c*x; n = len(y)
    lb = math.log(b); ph = np.arange(n+1)*lb/n; v = np.append(y, y[0]); w = (f*abs(c))**(2/3)
    R = [np.mean(w*np.interp((t+np.log(c*c/f)/3) % lb, ph, v)) for t in np.linspace(0, lb, 60)]
    return (max(R)-min(R))/(max(R)+min(R))

T = 1/3
CONST = [(.5,.5), (T,)*3, (.25,)*4, (.2,)*5, (.1,)*10, (.4,.6), (.3,.4,.3), (.25,.5,.25), (.2,.6,.2),
         (.4,.2,.4), (.1,.8,.1), (.45,.1,.45), (.2,.3,.5), (.1,.3,.6)]
LATT = [((.5,.5), 2), ((.25,.5,.25), 2), ((T,)*3, 3), ((.25,)*4, 4), ((.2,)*5, 5), ((.1,)*10, 10)]
def job(a):
    kind, *r = a
    return constant(*r) if kind == 'c' else profile(*r)
if __name__ == '__main__':
    jobs = [('c', p) for p in CONST]+[('c', p, .01) for p in CONST]+[('c', p, .01, 14., 24) for p in CONST]
    jobs += [('p', p, r) for p, r in LATT]
    with ProcessPoolExecutor(4) as ex: out = list(ex.map(job, jobs))
    n = len(CONST); C = .2197
    print('pattern                        constant  /free   coarser grid   coarser grid, longer interval')
    for p, a, b, c in zip(CONST, out, out[n:], out[2*n:]):
        name = ' '.join('%.3g' % q for q in p) if len(p) < 6 else '%d equal' % len(p)
        print('%-30s %.4f   %.2f   %.5f        %.5f' % (name, a, a/C, b, c))
    jj = [profile(p, r, .01, 12., 96) for p, r in LATT]
    print('\npieces that are powers of 1/b: the profile over 96 phases, and the relative swing of the risk')
    for (p, r), y, z in zip(LATT, out[3*n:], jj):
        i = [int(np.argmin(y)), int(np.argmax(y))]
        print('b=%-3d k=%-3d min %.4f max %.4f mean %.4f  largest swing %.2f%%  f=1/2+x %.2f%%' %
              (r, len(p), y.min(), y.max(), y.mean(), 100*(y.max()-y.min())/(y.max()+y.min()), 100*swing(y, r, .5, 1.)))
        print('             lengths %.3f and %.3f, mean from longer cells and a coarser grid %.4f' %
              tuple([8*r**(j/96)/r for j in i]+[z.mean()]))
