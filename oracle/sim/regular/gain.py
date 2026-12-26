# hindsight gain for f=1+a(x-1/2)+g sin(2 pi N x)/(2 pi N), n=6N^3/a^2 so that m0=N
import numpy as np
from multiprocessing import Pool
a=1.6; L=2**20; G=np.arange(L+1)/L
def run(t):
    N,g,seed,reps=t; n=6*N**3/a**2; r=np.random.default_rng([seed,N,int(100*g)])
    F=lambda x:x+a*(x*x-x)/2+g*(1-np.cos(2*np.pi*N*x))/(2*np.pi*N)**2
    f2=1+a*a/12+2*(a*g*(-1/(2*np.pi*N))/(2*np.pi*N))+g*g/(2*(2*np.pi*N)**2)  # int f^2
    M=np.arange(int(N-6*N**.75) if N>1300 else int(.3*N), int(N+8*N**.75))
    lam=n*np.diff(F(G)); E=[np.arange(m+1)/m for m in M]; P=[np.diff(F(e)) for e in E]
    s=np.array([m*(p@p) for m,p in zip(M,P)]); R=f2; mise=R-s+(M-s)/n; i0=mise.argmin()
    out=[];sw=np.sqrt(2/3*M*f2)/n
    for _ in range(reps):
        c=np.concatenate([[0],np.cumsum(r.poisson(lam))])/n; T=c[-1]
        ise=np.array([m*((np.diff(np.interp(e,G,c))-T*p)**2).sum() for m,p,e in zip(M,P,E)])+R-s
        i=ise.argmin(); out.append((ise[i0]-ise[i],float(i==i0)))
    w=[(sw*r.standard_normal(len(M))-(mise-mise[i0])).max() for _ in range(500)]
    return np.array(out),np.mean(w),M[i0],np.sqrt(N*np.log(N)*f2)/n
if __name__=="__main__":
    jobs=[(N,g,s,k) for N,k in((60,60),(200,40),(600,15),(1500,5)) for g in(0,1.5) for s in range(8)]
    jobs.sort(key=lambda j:-j[0])
    with Pool(4) as p: z=p.map(run,jobs,1)
    print("gain / (|f| sqrt(m log m)/n):   simulated, white-noise model;  P(hindsight = m*)")
    for N in(60,200,600,1500):
        for g in(0,1.5):
            u=[x for x,j in zip(z,jobs) if j[:2]==(N,g)];o=np.vstack([x[0] for x in u]);S=u[0][3]
            print(N,"n=%.1e"%(6*N**3/a**2),"g",g,"m*",u[0][2],"%.3f (%.3f)"%(o[:,0].mean()/S,o[:,0].std()/len(o)**.5/S),"model %.3f"%(np.mean([x[1] for x in u])/S),"P %.2f"%o[:,1].mean())
