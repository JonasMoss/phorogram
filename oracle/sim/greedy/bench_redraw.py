"""Time end-to-end fits, including the pilot. Run single threaded on a quiet host."""
from time import perf_counter
import numpy as np
from redraw import fit, prepare, partition
from practical import fit as original
from redraw_risk import draw


def edge_counts(a):
    n=a[-1]
    m=len(a)-1
    width=np.diff(a)
    start=a[np.maximum(0,np.arange(1,m+1)-8)]
    span=np.sum((a[:-1]-start)*width + width*(width+1)//2)
    redraw=a[np.minimum(m,np.arange(m)+8)]-a[:-1]
    redraw=np.sum(redraw*(redraw+1)//2) if m>8 else n*(n+1)//2
    return int(span), int(redraw),int(n*(n+1)//2)


def run():
    print("density,n,method,reps,median_ms,median_edge_fraction")
    rng=np.random.default_rng(71521)
    methods=['greedy','redraw','span','verified','full','original_dp']
    for name in ('linear','wave'):
        for n in (1000,10000,100000):
            times={key:[] for key in methods}
            fractions=[]
            for trial in range(12):
                x,_,_=draw(name,n,rng)
                for method in rng.permutation(methods):
                    t=perf_counter()
                    if method=='original_dp':
                        original(x,method='exact_grid',budget=0)
                    else:
                        fit(x,method)
                    elapsed=perf_counter()-t
                    if trial:times[method].append(1000*elapsed)
                _,p,g,_=prepare(x)
                if trial:
                    a=partition(p,g,'greedy')
                    span,redraw,full=edge_counts(a)
                    fractions.append((span/full,redraw/full))
            s,r=np.median(fractions,axis=0)
            frac=dict(verified='',span=s,redraw=r,full=1,original_dp=1,greedy=0)
            for method,ms in times.items():
                print(name,n,method,len(ms),round(np.median(ms),4),round(frac[method],6) if method!='verified' else '',sep=',')


if __name__=='__main__':
    run()
