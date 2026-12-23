"""Generate paired true loss and pilot loss. Run as described in README."""
import sys
import numpy as np
from experiment import sample
from practical import loss
from redraw import prepare, partition

NAMES = ['linear','beta','cusp','wave','spike','uniform']


def draw(name,n,rng):
    if name=='uniform':
        return rng.random(n), lambda t:t, 1.
    if name=='spike':
        # Mixture of uniform and a triangular spike with a non-dyadic mode.
        c,h,w = .37,.035,.2
        x = rng.random(n)
        mask = rng.random(n)<w
        x[mask] = rng.triangular(c-h,c,c+h,mask.sum())
        def F(t):
            z = np.clip((t-c)/h,-1.,1.)
            return (1-w)*t+w*np.where(z<0,(1+z)**2/2,1-(1-z)**2/2)
        return x,F,1+w*w*(2/(3*h)-1)
    return sample(name,n,rng)


def run(name, reps):
    print('density,n,rep,method,bins,occupied,risk,objective')
    for n in (1000,10000,100000):
        for r in range(reps):
            rng=np.random.default_rng([583195,n,r,NAMES.index(name)])
            x,F,f2=draw(name,n,rng)
            t,p,g,sq=prepare(x)
            truth=F(t)
            last=np.inf
            for method in ('greedy','redraw','span','full'):
                path=partition(p,g,method)
                obj=loss(path,p,g,sq)
                assert obj<=last+1e-11
                last=obj
                print(name,n,r,method,len(path)-1,(np.diff(p[path])>0).sum(),
                      loss(path,p,truth,f2),obj,sep=',')


if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]))
