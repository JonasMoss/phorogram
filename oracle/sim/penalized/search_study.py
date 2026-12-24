"""Independent calibration check for the 6/n rule, trend stage only."""
from concurrent.futures import ProcessPoolExecutor
import csv
import numpy as np
from adaptive import trend
from price_study import diagnostics
from rank_one import design
from relax_study import sample


def batch(args):
    law,n,shift,seed = args
    rng = np.random.default_rng(seed)
    rows = []
    for _ in range(100):
        if law=='wave':
            x = (sample(rng,n,True)+shift)%1
        else:
            x = rng.random(n)
            if law=='rising':
                x = np.sqrt(x)
        count,k,d,B,K = design(x,1)
        G = len(count)
        b = 2**(min(B,K).bit_length()-1)
        knots = trend(count,min(k,b//2),charge=6,steep=np.inf,radius=G//b)
        t = np.linspace(0,1,G+1)
        F = {'rising':t**2,'uniform':t,
             'wave':t+.8*np.sin(4*np.pi*(t-shift))/(4*np.pi)}[law]
        truth = np.diff(F)
        opt,corr = diagnostics(count,truth,knots)
        rows.append((len(knots)-1,opt,corr))
    return rows


if __name__=='__main__':
    cases = [('wave',n,s) for n in (1000,4096,32768) for s in (0,1/16)]
    cases += [('rising',4096,0),('uniform',4096,0)]
    with ProcessPoolExecutor(4) as pool,open('search.csv','w') as out:
        w = csv.writer(out,lineterminator='\n')
        w.writerow('law n shift blocks optimism correction gapSE unit unitSE'.split())
        for i,case in enumerate(cases):
            jobs = [(*case,90351+10*i+j) for j in range(10)]
            m,o,c = np.vstack(list(pool.map(batch,jobs))).T
            # Ratio with the partition-independent -2/n convention.
            unit = (o.mean()+2)/m.mean()
            se = lambda x: x.std(ddof=1)/np.sqrt(len(x))
            values = m.mean(),o.mean(),c.mean(),se(o-c),unit,se(o-unit*m)/m.mean()
            w.writerow([*case,*values])
            print(*case,np.round(values,3),flush=True)
