"""Analyze independent groups of eight same-path fits. Usage in README."""
from pathlib import Path
import csv
import sys
import numpy as np

def read(path, grids, reps):
    data=np.loadtxt(path,skiprows=1,delimiter=',')
    if len(grids)==1:
        data=np.column_stack((np.full(len(data),grids[0]),data))
    data=data[np.lexsort((data[:,2],data[:,1],data[:,0]))]
    data=data.reshape(len(grids),reps,8,8)
    assert np.all(data[:,:,:,0]==np.array(grids)[:,None,None])
    assert np.all(data[:,:,:,1]==np.arange(reps)[None,:,None])
    assert np.all(data[:,:,:,2]==np.arange(8))
    for r,a in zip(grids,data):
        s,full,cost,bias,wide=a.transpose(2,0,1)[3:]
        yield r,s,dict(full=full,cost=cost,bias=bias,mass=cost-bias,wide=wide)


def coefficients(s,x,k):
    centered=x-x.mean(axis=1,keepdims=True)
    complex_score=2*(centered*np.exp(2j*np.pi*k*s)).mean(axis=1)
    return np.column_stack((complex_score.real,complex_score.imag))


def summarize(x,y):
    # y is an independent sample of paired real and imaginary coefficients.
    a=y.mean(axis=0)
    cov=np.cov(y.T)/len(y)
    se=np.sqrt(cov.diagonal())
    wald=a@np.linalg.solve(cov,a)
    # Radius of a circle containing the asymptotic 95% confidence ellipse.
    radius=np.sqrt(-2*np.log(.05)*np.linalg.eigvalsh(cov)[-1])
    # RMS component SE if each of the eight phases had independent paths.
    independent=np.sqrt(2*x.var(axis=0,ddof=1).mean()/(8*len(y)))
    return [x.mean(),*a,*se,cov[0,1],np.exp(-wald/2),np.linalg.norm(a)+radius,
            independent,independent/np.sqrt(cov.trace()/2)]


if __name__=='__main__':
    folder=Path(sys.argv[1])
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('study,L,r,reps,quantity,k,mean,cos,sin,se_cos,se_sin,cov,p,upper95,unpaired_se,improvement'.split(','))
    specs=[('main',512,[32],16000),('main',256,[128],7000),('main',1024,[64],18000),
           ('nested',256,[32,64,128,256],3000)]
    for label,L,grids,n in specs:
        filename=f'h{grids[0]}_{L}.csv' if label=='main' else 'hnested.csv'
        ref={}
        for r,s,metrics in read(folder/filename,grids,n):
            for name,x in metrics.items():
                for k in ([1,2,3] if name=='cost' else [1]):
                    y=coefficients(s,x,k)
                    def report(kind,values):
                        out.writerow([kind,L,r,n,name,k]+[f'{v:.9g}' for v in values])
                    report(label,summarize(x,y))
                    if label=='nested':
                        if r==32:
                            ref[name,k]=x,y
                        else:
                            x0,y0=ref[name,k]
                            report('minus32',summarize(x-x0,y-y0))
