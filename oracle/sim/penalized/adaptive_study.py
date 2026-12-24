"""Fresh paired wave, phase and nonperiodic controls."""
from concurrent.futures import ProcessPoolExecutor
import csv
import numpy as np
from rank_one import design
from relaxed import relaxed
from adaptive import select
from relax_study import sample
from wave import oracle


def trial(args, methods=None):
    rep,law,x,shift = args
    n = len(x)
    x = (x+shift)%1
    params = design(x,1)
    count,k,d,B,K = params
    G = len(count)
    t = np.arange(G+1)/G
    if law=='rising':
        mass,norm2 = t*t,4/3
    elif law=='uniform':
        mass,norm2 = t,1.
    else:
        W = 4*np.pi
        mass = t+.8*(np.sin(W*(t-shift))+np.sin(W*shift))/W
        norm2 = 1.32
    p = np.r_[0,np.cumsum(count)]/n
    def loss(idx):
        h = np.diff(p[idx])/np.diff(t[idx])
        return n**(2/3)*(norm2+h@np.diff(p[idx]-2*mass[idx]))
    best = loss(oracle(count,B,mass,G))
    base,flag = relaxed(*params)
    rows = []
    if methods is None:
        methods = [('regular',None),('fixed',dict(fixed=True)),
                   ('variable',dict(steep=0)),('adaptive',{})]
    for method,opts in methods:
        if opts is None:
            idx,guard = base,flag
            knots = np.arange(0,G+1,G//min(k,2**(min(B,K).bit_length()-2)))
        else:
            idx,knots,guard = select(params,**opts)
        score = loss(idx)
        assert best<=score+1e-8 and len(idx)<=B+1
        rows.append((rep,law,n,shift,k,d,method,len(knots)-1,len(idx)-1,
                     int(guard),best,score,' '.join(map(str,knots))))
    return rows


def draws(seed=15673):
    rng = np.random.default_rng(seed)
    for n in (4096,1000,32768):
        for i in range(100):
            x = sample(rng,n,True)
            for shift in (0,1/16):
                yield i,'wave',x,shift
    for i in range(100):
        x = rng.random(4096)
        yield i,'rising',np.sqrt(x),0
        yield i,'uniform',x,0


if __name__=='__main__':
    with ProcessPoolExecutor(4) as pool,open('adaptive.csv','w') as out:
        w = csv.writer(out,lineterminator='\n')
        w.writerow('rep law n shift k d method blocks bins guard oracle loss knots'.split())
        for i,rows in enumerate(pool.map(trial,draws())):
            w.writerows(rows)
            if i%50==49:
                out.flush()
                print(i+1,flush=True)
