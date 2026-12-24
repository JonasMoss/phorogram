"""Same seed, draws and cap as study.py. No TV, to isolate the cuts."""
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from rank_one import design, solve
from relaxed import relaxed
from study import oracle


def sample(rng, n, wave):
    if not wave:
        return np.sqrt(rng.random(n))
    x = rng.random(n)
    reject = rng.random(n)*1.8 > 1+.8*np.cos(4*np.pi*x)
    while reject.any():
        x[reject] = rng.random(sum(reject))
        reject[reject] = rng.random(sum(reject))*1.8 > 1+.8*np.cos(4*np.pi*x[reject])
    return x


def trial(args):
    x, wave = args
    n = len(x)
    count,k,d,B,K = design(x,1)
    G = len(count)
    t = np.arange(G+1)/G
    mass = t+.8*np.sin(4*np.pi*t)/(4*np.pi) if wave else t*t
    norm2 = 1.32 if wave else 4/3
    p = np.r_[0,np.cumsum(count)]/n
    opt = oracle(count,B,mass,norm2)
    b = 2**(min(B,K).bit_length()-1)
    base = np.arange(0,G+1,G//b) if d>B else list(solve(count,k,d,B).cuts)
    keep, g1 = relaxed(count,k,d,B,K,pin=True)
    free, g2 = relaxed(count,k,d,B,K)
    row = [opt]
    for idx in (base,keep,free):
        h = np.diff(p[idx])/np.diff(t[idx])
        loss = norm2 + h @ np.diff(p[idx]-2*mass[idx])
        assert len(h)<=B and opt<=loss+1e-12
        row.append(loss)
    return (np.array(row)*n**(2/3), g1, g2, int(len(free)!=len(keep) or
            not np.array_equal(free,keep)), int(any(i not in free for i in range(G//k,G,G//k))))


if __name__=='__main__':
    rng = np.random.default_rng(8123)
    print('density,n,oracle,original,block_width,free_width,block_se,free_se,guards_block,guards_free,changed,crossed')
    with ProcessPoolExecutor(4) as pool:
        for wave in (False,True):
            for n in (125,1000,4096,32768):
                rows = list(pool.map(trial, ((sample(rng,n,wave),wave) for _ in range(100))))
                data = np.stack([r[0] for r in rows])
                se = (data[:,2:]-data[:,1:2]).std(axis=0,ddof=1)/10
                print('wave' if wave else 'rising',n,
                      *(f'{v:.5f}' for v in [*data.mean(0),*se]),
                      *np.sum([r[1:] for r in rows],axis=0),sep=',',flush=True)
