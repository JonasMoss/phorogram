"""Sensitivity on the wave density on a fresh seed, cap multiplier one."""
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from rank_one import design, solve
from relaxed import relaxed
from relax_study import sample

FACTORS = (1., 1.125, 1.25, 1.5)


def run(x):
    n = len(x)
    count,k,d,B,K = design(x,1)
    G = len(count)
    b = 2**(min(B,K).bit_length()-1)
    t = np.arange(G+1)/G
    mass = t+.8*np.sin(4*np.pi*t)/(4*np.pi)
    p = np.r_[0,np.cumsum(count)]/n

    def loss(idx):
        h = np.diff(p[idx])/np.diff(t[idx])
        return n**(2/3)*(1.32 + h @ np.diff(p[idx]-2*mass[idx]))

    base = np.arange(0,G+1,G//b) if d>B else list(solve(count,k,d,B).cuts)
    fits = [loss(relaxed(count,k,d,B,K,factor=a)[0]) for a in FACTORS]
    # Extra diagnostic only when the old pins spend the whole budget.
    if d >= B and k >= 2:
        k //= 2
        d = k * 2**max(1, ((K//k).bit_length()-1)//2)
    return [loss(base), *fits, loss(relaxed(count,k,d,B,K,factor=1.125)[0])]


if __name__ == '__main__':
    rng = np.random.default_rng(9341)
    print('n,factor,original,free_width,difference,se')
    with ProcessPoolExecutor(4) as pool:
        for n in (1000,4096,32768):
            data = np.array(list(pool.map(run,(sample(rng,n,True) for _ in range(100)))))
            for a,col in zip((*FACTORS,'coarser_1.125'),data.T[1:]):
                delta = col-data[:,0]
                print(n,a,*(f'{v:.5f}' for v in (data[:,0].mean(),col.mean(),delta.mean(),
                                                 delta.std(ddof=1)/10)),sep=',',flush=True)
