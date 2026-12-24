"""Run e.g. OPENBLAS_NUM_THREADS=1 python experiment.py linear 10000 200."""
import sys
import numpy as np
from practical import dp, refine, compress, pilot, integrals, loss


def sample(name,n,rng):
    if name=='linear':
        return (np.sqrt(1+8*rng.random(n))-1)/2, lambda u:u*(1+u)/2, 13/12
    if name=='beta':
        return rng.beta(2,2,n), lambda u:u*u*(3-2*u), 1.2
    if name=='wave':
        x=[]
        while len(x)<n:
            t=rng.random(n)
            x.extend(t[rng.random(n)*1.65<1+.65*np.cos(4*np.pi*t)])
        return np.array(x[:n]),lambda u:u+.65*np.sin(4*np.pi*u)/(4*np.pi),1+.65**2/2
    if name=='cusp':
        x=[]
        while len(x)<n:
            t=rng.random(n)
            x.extend(t[rng.random(n)*1.6<.6+1.6*np.abs(t-.5)])
        return np.array(x[:n]),lambda u:.6*u+.8*((u-.5)*abs(u-.5)+.25),1+.8**2/12
    raise ValueError(name)


def run(name,n,reps):
    cells = 8*int(np.ceil(8*np.cbrt(n)))
    edges = np.arange(cells+1)/cells
    for r in range(reps):
        rng = np.random.default_rng([723,n,r,['linear','beta','wave','cusp'].index(name)])
        x,F,f2=sample(name,n,rng)
        p = np.r_[0., np.cumsum(np.histogram(x,bins=edges)[0])/n]
        f = F(edges)
        v = pilot(x)
        g,sq = integrals(v,edges)
        def record(rule,k):
            true = loss(k,p,f,f2)
            obj = loss(k,p,g,sq)
            print(name,n,r,rule,len(k)-1,(np.diff(p[k])>0).sum(),true,obj,sep=',')
            return obj
        record('truth64',dp(p,f))
        optimum = record('pilot64',dp(p,g))
        s = refine([0,cells],p,g)
        record('split',s)
        record('split_move',refine(s,p,g))
        a = 8*dp(p[::8],g[::8])
        start = record('pilot8',a)
        b = refine(a,p,g)
        moved = record('hybrid',b)
        pruned = record('compact',compress(b,p,g,sq))
        assert optimum-1e-12 <= moved <= start+1e-12 and pruned <= 1.05*moved+1e-12
        # Equal widths, leave-one-out least squares over a geometric sequence of counts.
        best=np.inf
        for m in np.unique(np.rint(np.geomspace(1,8*np.cbrt(n),32)).astype(int)):
            y=np.bincount(np.minimum((x*m).astype(int),m-1),minlength=m)/n
            score=m*((2-(n+1)*(y@y))/(n-1))
            if score<best:
                best=score
                risk=f2+m*(y@(y-2*np.diff(F(np.arange(m+1)/m))))
                count=m
                occ=(y>0).sum()
        print(name,n,r,'equalCV',count,occ,risk,'',sep=',')


if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
