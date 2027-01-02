import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, csv
from scipy.special import ndtr
from multiprocessing import Pool
from line import scores

def draw(name,rng,r,n):
    shape=(r,n)
    if name=='normal':
        x=rng.normal(size=shape); F=ndtr; f2=1/(2*np.sqrt(np.pi))
    elif name=='laplace':
        x=rng.laplace(size=shape); F=lambda t:.5+.5*np.sign(t)*(-np.expm1(-abs(t))); f2=.25
    elif name in ('bimodal','spike'):
        w,a,s=(.5,1.4,.5) if name=='bimodal' else (.8,0.,1.)
        b,u=(-a,s) if name=='bimodal' else (.45,.08)
        x=np.where(rng.random(shape)<w,rng.normal(a,s,shape),rng.normal(b,u,shape))
        F=lambda t:w*ndtr((t-a)/s)+(1-w)*ndtr((t-b)/u)
        f2=(w*w/s+(1-w)**2/u)/(2*np.sqrt(np.pi))+2*w*(1-w)*np.exp(-(a-b)**2/(2*(s*s+u*u)))/np.sqrt(2*np.pi*(s*s+u*u))
    elif name=='exponential':
        x=rng.exponential(size=shape); F=lambda t:-np.expm1(-np.maximum(t,0)); f2=.5
    elif name=='halfnormal':
        x=np.abs(rng.normal(size=shape)); F=lambda t:2*ndtr(np.maximum(t,0))-1; f2=1/np.sqrt(np.pi)
    elif name=='gamma2':
        x=rng.gamma(2,size=shape); F=lambda t:1-np.exp(-t)*(1+t); f2=.25
    elif name=='fastslow':
        x=rng.exponential(np.where(rng.random(shape)<.5,1.,.15))
        F=lambda t:1-.5*np.exp(-t)-.5*np.exp(-t/.15)
        f2=.125*(1+1/.15)+.5/1.15
    else: raise ValueError(name)
    return x/4,lambda y:F(4*y),4*f2

names=['normal','laplace','bimodal','spike','exponential','halfnormal','gamma2','fastslow']
def run(job):
    name,n,seed,r=job
    half=name in names[4:]
    x,F,f2=draw(name,np.random.default_rng(seed),r,n)
    ms,p,c,L=scores(x,half,(F,f2))
    risk=[]
    for m,phase in zip(ms,p):
        z=(np.arange(0 if half else -12*m,12*m+1)+phase)/m
        prob=np.diff(F(z))
        risk.append(f2+m/n-(1+1/n)*m*(prob@prob))
    risk=np.array(risk)
    out=[]
    for grid in (['anchored'] if half else ['anchored','shifted']):
        ok=np.where((p==0)|(grid=='shifted'))[0]
        opt=ok[L[ok].argmin(0)]
        fixed=ok[risk[ok].argmin()]
        choices={'hindsight':opt,'fixed':np.full(r,fixed)}
        for label,idx in zip(['weighted','cv_weights','single','LSCV'],c[ok].argmin(0)):
            choices[label]=ok[idx]
        for label,ix in choices.items():
            out.extend([name,n,grid,seed,i,label,risk[fixed]/4,L[k,i]/4,ms[k],p[k],int(k==opt[i]),int(ms[k]==ms.max())] for i,k in enumerate(ix))
    return out
if __name__=='__main__':
    jobs=[(name,n,2500000+10000*i+100*j+k,50) for i,n in enumerate([100,1000]) for j,name in enumerate(names) for k in range(10)]
    jobs += [(name,10000,2520000+100*j+k,5) for j,name in enumerate(names) for k in range(20)]
    with open('draws.csv','w') as f, Pool(3) as pool:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('density n grid seed id rule fixed loss m phase exact ceiling'.split())
        for rows in pool.imap(run,jobs):
            w.writerows(rows);f.flush()
