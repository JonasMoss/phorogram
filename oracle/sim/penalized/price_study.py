"""Paired block price comparison and search optimism measured against cell truth."""
from concurrent.futures import ProcessPoolExecutor
import csv
import numpy as np
from adaptive_study import draws, trial
from rank_one import design

METHODS = [(str(c),dict(geometry='haar',charge=c)) for c in (6,4,'ure')]


def diagnostics(count,truth,knots):
    # Weighted midpoint values of the continuous projected trend.
    G,n = len(count),sum(count)
    p = np.asarray(count)/n
    fitted = np.zeros(G)
    diagonal = energy = 0.
    for a,b in zip(knots,knots[1:]):
        t = (np.arange(a,b)+.5-(a+b)/2)/G
        width = (b-a)/G
        u = p[a:b]
        fitted[a:b] = u.sum()/width+12*(u@t)*t/width**3
        diagonal += u@(1/width+12*t**2/width**3)
        energy += u@fitted[a:b]
    # Subtract a common deterministic function from the empirical process
    # to reduce variance. The expectation of the subtraction is zero.
    optimism = 2*n*((p-truth)@(fitted-G*truth))
    return optimism,2*n*(diagonal-energy)/(n-1)


def run(args):
    _,law,x,shift = args
    count = design((x+shift)%1,1)[0]
    t = np.linspace(0,1,len(count)+1)
    F = {'rising':t**2,'uniform':t,
         'wave':t+.8*np.sin(4*np.pi*(t-shift))/(4*np.pi)}[law]
    result = []
    for row in trial(args,METHODS):
        knots = list(map(int,row[-1].split()))
        result.append((*row,*diagnostics(count,np.diff(F),knots)))
    return result


def summarize(path):
    groups = {}
    with open(path) as f:
        for r in csv.DictReader(f):
            g = groups.setdefault((r['law'],r['n'],r['shift']),{})
            g.setdefault(r['method'],[]).append([float(r[k]) for k in
                         ('loss','blocks','optimism','correction','guard')])
    for key,g in groups.items():
        a = np.array([g[m] for m,_ in METHODS])
        assert a.shape == (3,100,5)
        diff = a[2,:,0]-a[0,:,0]
        print(*key,'loss',a.mean(1)[:,0].round(3),'paired SE',round(diff.std(ddof=1)/10,3),
              'blocks',a.mean(1)[:,1].round(2),'fallback',a[:,:,4].sum())
        for (name,_),v in zip(METHODS,a):
            excess = v[:,2]-v[:,3]
            print(name,'optimism, correction',v.mean(0)[2:4].round(2),
                  'gap SE',round(excess.std(ddof=1)/10,2))


if __name__=='__main__':
    path = 'price.csv'
    with ProcessPoolExecutor(4) as pool,open(path,'w') as out:
        w = csv.writer(out,lineterminator='\n')
        w.writerow('rep law n shift k d method blocks bins guard oracle loss knots optimism correction'.split())
        w.writerows(row for group in pool.map(run,draws(287601)) for row in group)
    summarize(path)
