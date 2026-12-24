"""Run from this directory with the compiled helper, see README."""
import ctypes as ct
import sys
import numpy as np
from practical import pilot, integrals, refine
from experiment import sample

lib=ct.CDLL(sys.argv[1])
ptr=lambda t:np.ctypeslib.ndpointer(t,ndim=1,flags='C_CONTIGUOUS')
lib.blocks.argtypes=[ct.c_int,ct.c_double,ptr(np.float64),ptr(np.float64),ct.c_int,
                     ptr(np.int32),ptr(np.float64)]
lib.blocks.restype=None


def scores(p,g,dx,k):
    out=np.empty(7)
    lib.blocks(len(p)-1,dx,p,g,len(k)-1,np.asarray(k,dtype=np.int32),out)
    assert out[0]+1e-9>=out[1]>=out[-1]-1e-9
    assert np.max(np.diff(out[[0,2,3,4,5,6]]))<1e-9
    return out


def record(name,n,r,target,p,g,dx,sq):
    k=refine([0,len(p)-1],p,g)
    out=scores(p,g,dx,k)+sq
    print(name,n,r,target,len(k)-1,*out,sep=',')


def empirical(name,n,reps):
    cells=8*int(np.ceil(8*np.cbrt(n)))
    edges=np.arange(cells+1)/cells
    for r in range(reps):
        rng=np.random.default_rng([723,n,r,['linear','beta','wave','cusp'].index(name)])
        x,F,f2=sample(name,n,rng)
        p=np.r_[0.,np.cumsum(np.histogram(x,bins=edges)[0])/n]
        record(name,n,r,'truth',p,F(edges),1/cells,f2)
        g,sq=integrals(pilot(x),edges)
        record(name,n,r,'pilot',p,g,1/cells,sq)


def brownian(mesh,reps):
    L=32
    n=L*mesh
    g=(np.arange(n+1)/mesh)**2/2
    for r in range(reps):
        rng=np.random.default_rng([95217,r])
        w=np.r_[0.,rng.normal(size=256*L).cumsum()/16]
        p=g+w[::256//mesh]
        record('brownian',mesh,r,'linear',p,g,1/mesh,L**3/3)


if __name__=='__main__':
    name=sys.argv[2]
    if name=='brownian':
        for mesh,reps in [(32,500),(64,500),(128,300),(256,100)]:
            brownian(mesh,reps)
    else:
        for n in (1000,10000,100000):
            empirical(name,n,150)
