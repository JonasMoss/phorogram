"""Check the deletion identity on independent draws from known cell laws."""
from concurrent.futures import ProcessPoolExecutor
import csv
import numpy as np
from search_df import search_df


def batch(job):
    law,n,s,seed = job
    rng = np.random.default_rng(seed)
    G = {1000:64,4096:64,32768:128}[n]
    t = np.linspace(0,1,G+1)
    F = {'wave':t+.8*np.sin(4*np.pi*(t-s))/(4*np.pi),'rising':t*t,'uniform':t}[law]
    return [search_df(c) for c in rng.multinomial(n+1,np.diff(F),size=100)]


if __name__=='__main__':
    with open('search.csv') as f:
        cases = list(csv.DictReader(f))
    with ProcessPoolExecutor(4) as pool,open('df.csv','w') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow('law n shift reps scale count location total SE direct directSE'.split())
        for i,row in enumerate(cases):
            key = row['law'],int(row['n']),float(row['shift'])
            jobs = [(*key,563701+i*100+j) for j in range(30)]
            x = np.vstack(list(pool.map(batch,jobs)))
            y = x.sum(1)
            direct = (float(row['optimism'])-float(row['correction']))/2
            stats = [*x.mean(0),y.mean(),y.std(ddof=1)/np.sqrt(len(y)),direct,float(row['gapSE'])/2]
            writer.writerow([*key,len(y),*stats])
            print(*key,np.round(stats,3),flush=True)
