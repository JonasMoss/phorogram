"""Summarize the paired tilt experiments. Arguments are pilot and confirmation CSV paths."""
import csv
import sys
import numpy as np

out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['study','r','n','comparison','bias','bias_se','mass','mass_se','risk','risk_se','imbalance','imbalance_se'])
for path,label,count in zip(sys.argv[1:],['explore','confirm'],[900,3000]):
    data=np.loadtxt(path,delimiter=',',skiprows=1)
    for r in np.unique(data[:,1]).astype(int):
        rows=data[data[:,1]==r]
        weights=np.unique(rows[:,3])
        a=rows[np.lexsort((rows[:,3],rows[:,0]))].reshape(count,len(weights),6)
        assert np.all(a[:,:,3]==weights) and np.all(a[:,:,0]==np.arange(count)[:,None])
        scores={w:a[:,j,4:6] for j,w in enumerate(weights)}
        def report(name,pair):
            stats=[]
            for x in [pair[:,0],pair[:,1],pair.sum(axis=1),(pair[:,1]-2*pair[:,0])/3]:
                stats.extend([x.mean(),x.std(ddof=1)/np.sqrt(len(x))])
            out.writerow([label,r,count,name]+[f'{x:.9g}' for x in stats])
        report('baseline',scores[1])
        for w in weights:
            if w!=1:report(f'change_{w}',scores[w]-scores[1])
        for step in [.01,.05,.09]:
            if 1+step in scores:
                report(f'slope_{step}',(scores[1+step]-scores[1-step])/(2*step))
