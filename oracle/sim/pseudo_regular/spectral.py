"""Independent follow-up with a cosine series pilot and the same final grid."""
import numpy as np
from scipy.fft import dct, idct
from runs import counts, heights, block_table, allocate, fit_blocks
from shapes import shapes, best_regular, grid_oracle

def pilot(x, g):
    # Orthogonal DCT of a much finer count histogram. Fit a nested
    # cosine series by unbiased risk estimation on that fine grid.
    m = 4*g
    f = counts(x,m)/len(x)*m
    a = dct(f,norm='ortho')/np.sqrt(m)
    # phi_j^2 = 1 + cos(2 pi j x) at the elementary midpoints.
    var = (1+a[2:2*g:2]/np.sqrt(2)-a[1:g]**2)/(len(x)-1)
    criterion = np.r_[0., np.cumsum(2*var-a[1:g]**2)]
    k = int(criterion.argmin())
    a[k+1:] = 0.
    return idct(a*np.sqrt(m),norm='ortho').reshape(g,4).mean(axis=1)/g, k

def fit_cosine(x):
    t = int(np.cbrt(len(x)))
    blocks = max(1,t//8)
    g = 32*blocks
    target,k = pilot(x,g)
    f = np.r_[0, target.cumsum()]
    z = np.r_[0,counts(x,g).cumsum()/len(x)]
    tables = []
    for block in range(blocks):
        i,j = np.indices((33,33))+32*block
        p = z[j]-z[i]
        tables.append(block_table(p*(p-2*(f[j]-f[i]))*g/np.maximum(j-i,1)))
    _, paths = allocate(tables,max(1,t//2))
    e = np.array([0]+[32*b+j for b,path in enumerate(paths) for j in path[1:]])/g
    return e, heights(x,e), k

def experiment(key,n,reps,seed):
    f = shapes[key]
    square,d,_ = best_regular(f,n)
    t = int(np.cbrt(n))
    edges = np.linspace(0,1,d+1)
    rng = np.random.default_rng(seed)
    data = []
    for _ in range(reps):
        x = f.sample(rng,n)
        def loss(e,y): return t*t*(square+y@(np.diff(e)*y-2*np.diff(f.cdf(e))))
        e,y,k = fit_cosine(x)
        assert 1+np.count_nonzero(abs(np.diff(np.diff(e)))>1e-12)<=t//2
        assert np.isclose(y@np.diff(e),1.)
        row = [loss(edges,heights(x,edges)),loss(*fit_blocks(x)),
               loss(e,y),loss(*grid_oracle(f,x,t)),k,len(y)]
        assert row[3]<=min(row[1:3])+1e-7
        data.append(row)
    a = np.array(data)
    diff = a[:,2]-a[:,0]
    se = lambda v: v.std(ddof=1)/np.sqrt(reps)
    return [key,n,reps,seed,*[round(v,6) for v in [*a.mean(axis=0),se(a[:,2]),diff.mean(),se(diff)]]]

if __name__ == '__main__':
    print('shape n reps seed regular H8 cosine oracle degree bins se_cosine diff se_diff')
    for n,reps in [(4096,160),(32768,120)]:
        for i,key in enumerate(shapes):
            print(*experiment(key,n,reps,n+7301+i),flush=True)
