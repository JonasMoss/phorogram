# pilot = least squares linear spline, K=2*N^(1/4) cells, from the first n^(3/4) points or from all n
import numpy as np
from multiprocessing import Pool
from scipy.stats import norm
from scipy.linalg import solveh_banded
pi=np.pi; Z=norm.cdf(.6/.13)-norm.cdf(-.4/.13)
FS={"cos":lambda x:x+.6*np.sin(pi*x)/pi+.2*np.sin(3*pi*x)/(3*pi),
    "bump":lambda x:.4*x+.6*(norm.cdf((x-.4)/.13)-norm.cdf(-.4/.13))/Z,
    "tent":lambda x:x+.8*np.where(x<.4,x*x/.4-x,-.6+((.6**2-(1-x)**2)/.6)+(.4-.4)+.6-(x-.4)) }  # density .2+1.6*tent, kink at .4
G=np.linspace(0,1,200001)
def spline(x):
    n=len(x);K=max(2,int(round(2*n**.25))); y=x*K; j=np.minimum(y.astype(int),K-1); t=y-j
    b=(np.bincount(j,1-t,K+1)+np.bincount(j+1,t,K+1))/n
    B=np.zeros((2,K+1));B[1]=2/(3*K);B[1,[0,-1]]=1/(3*K);B[0,1:]=1/(6*K)
    c=solveh_banded(B,b); kn=np.arange(K+1)/K; I=np.r_[0,np.cumsum((c[1:]+c[:-1])/(2*K))]
    def Gf(u):
        i=np.minimum((u*K).astype(int),K-1);s=u-kn[i]; return I[i]+c[i]*s+(c[i+1]-c[i])*K*s*s/2
    return Gf
def run(t):
    d,n,seed,reps=t;F=FS[d];r=np.random.default_rng([seed,n]);FG=F(G); assert abs(FG[-1]-1)<1e-9 and np.diff(FG).min()>0
    fg=np.diff(FG)/np.diff(G);R=(fg**2).mean();A=(np.diff(fg)**2).sum()*(len(G)-1)
    M=np.arange(2,int(2.5*(A*n/6)**(1/3))+3);E=[np.arange(m+1)/m for m in M];P=[np.diff(F(e)) for e in E]
    s=np.array([m*(p@p) for m,p in zip(M,P)]);mise=R-s+(M-s)/n;i0=mise.argmin();out=[]
    for _ in range(reps):
        x=np.interp(r.random(n),FG,G); g1=spline(x[:int(n**.75)]);g2=spline(x);x.sort()
        Q=[np.diff(np.searchsorted(x,e[1:-1]),prepend=0,append=n)/n for e in E]
        ise=np.array([m*((q-p)**2).sum() for m,q,p in zip(M,Q,P)])+R-s
        ix=[np.argmin([m*(q@q)-2*m*(q@np.diff(g(e))) for m,q,e in zip(M,Q,E)]) for g in(g1,g2)]
        out.append([(ise[i]-ise[i0])/mise[i0] for i in ix+[ise.argmin()]])
    return np.array(out)
if __name__=="__main__":
    jobs=[(d,n,s,k) for d in FS for n,k in((10000,60),(100000,30),(1000000,8)) for s in range(8)]
    jobs.sort(key=lambda j:-j[1])
    with Pool(4) as p:z=p.map(run,jobs,1)
    for d in FS:
        for n in(10000,100000,1000000):
            o=np.vstack([x for x,j in zip(z,jobs) if j[:2]==(d,n)]);m=o.mean(0);se=o.std(0)/len(o)**.5
            print(d,n,"small pilot %.3f(%.3f) full pilot %.3f(%.3f) hindsight %.3f(%.3f)"%tuple(np.c_[m,se].ravel()),"scores %.2f %.2f"%tuple(m[:2]/m[2]))
