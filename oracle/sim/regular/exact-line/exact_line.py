"""Exact choice on R and [0,inf). Loss L and criterion C = |f_G|^2 - 2<f_G, g>, g the least squares spline
with knot spacing a n^(-1/4). Modes: menu (origin 0, 1/h integer), cont (1/h in steps of .05, origin 0 on the
half-line, 16 origins on the line). 'loo' drops the diagonal of the pilot term.
usage: exact_line.py menu|cont"""
import numpy as np, sys
from multiprocessing import Pool
from scipy.stats import norm, laplace, expon
from scipy.linalg import solveh_banded
CELLS=2**18
D={"normal":(norm.cdf,1/(2*np.pi**.5),1/(4*np.pi**.5),6.5),"laplace":(laplace.cdf,.25,.25,17.),"halfexp":(expon.cdf,.5,.5,17.)}
def run(t):
    mode,d,m0,seed,reps=t; H=d=='halfexp'; cont=mode=='cont'; OF=16 if cont and not H else 1
    F,R2,A,Z=D[d]; n=6*m0**3/A; r=np.random.default_rng([seed,m0]); As=(1,2)
    G=np.linspace(0 if H else -Z,Z,CELLS+1); FG=F(G); lam=n*np.diff(FG); mid=(G[1:]+G[:-1])/2; dG=G[1]-G[0]
    w=min(.6*m0,2.5*m0**.75); th=np.arange(m0-w,m0+w,.05) if cont else np.arange(int(m0-w),int(m0+w)+1)
    Cs=[];sp=[];co_=[]
    for _ in range(reps):
        c=r.poisson(lam); Cs.append(np.r_[0,np.cumsum(c/c.sum())])
    for a in As:
        hK=a*n**-.25; k0=int(np.ceil(Z/hK))+1; kn=np.arange(0 if H else -k0,k0+1)*hK; nk=len(kn)
        Bd=np.zeros((2,nk)); Bd[1]=2*hK/3; Bd[1,[0,-1]]=hK/3; Bd[0,1:]=hK/6
        u=(mid-kn[0])/hK; j=u.astype(int); v=u-j; Is=[]
        for C in Cs:
            q=np.diff(C); b=np.bincount(j,q*(1-v),nk)+np.bincount(j+1,q*v,nk); co=solveh_banded(Bd,b)
            Is.append((co,np.r_[0,np.cumsum((co[1:]+co[:-1])*hK/2)]))
        sp.append((hK,kn,nk,j,v,Is))
    def prim(co,I,kn,hK,nk,x):
        w=np.clip((x-kn[0])/hK,0,nk-1.000001); i=w.astype(int); s=(w-i)*hK
        return I[i]+co[i]*s+(co[i+1]-co[i])/hK*s*s/2
    L=np.empty((reps,len(th),OF)); K=np.zeros((2*len(As),)+L.shape); off=np.arange(OF)/OF
    for i,x in enumerate(th):
        J=int(np.ceil(Z*x))+1; e=((np.arange(0 if H else -J,J+1)[None]+off[:,None])/x).ravel()
        sh=lambda y:np.diff(y.reshape(OF,-1),axis=1)
        p=sh(np.interp(e,G,FG)); pp=x*(p*p).sum(1)
        for l,(hK,kn,nk,j,v,Is) in enumerate(sp):
            if not cont: # diagonal k_G(x,x): average over the bin of x of k(x,.)
                b0=np.floor(mid*x)/x; b1=b0+1/x
                def hat(m,y):  # primitive of hat function m at y
                    z=np.clip((y-kn[0])/hK-m,-1,1); return hK*np.where(z<0,(1+z)**2/2,.5+z-z*z/2)
                KG=np.zeros(len(mid))
                for s in(-1,0,1,2):
                    lo=j+s; mass=x*(hat(lo,b1)-hat(lo,b0))*(lo>=0)
                    for t_,wt in((0,1-v),(1,v)): KG+=mass*wt*ginv(j+t_,lo,hK,H)
            for a,C in enumerate(Cs):
                q=sh(np.interp(e,G,C)); K[l,a,i]=x*(q*q-2*q*sh(prim(*Is[a],kn,hK,nk,e))).sum(1)
                if l==0: L[a,i]=R2-pp+x*((q-p)**2).sum(1)
                if not cont: K[2+l,a,i]=K[l,a,i]+2/n*(np.diff(C)*KG).sum()
    sV=np.sqrt(2*R2*m0)/n; ln=np.sqrt(np.log(n)); out=[]
    for a in range(reps):
        k=np.unravel_index(L[a].argmin(),L[a].shape); T=th[:,None]-th[k[0]]; b=abs((off[None]-off[k[1]]+.5)%1-.5); dist=np.maximum(abs(T),b+0*T)
        row=[(L[a][dist>=e].min()-L[a].min())/sV*ln for e in((.25,.5) if cont else (1,1))]
        for l in range(4 if not cont else 2):
            q=np.unravel_index(K[l,a].argmin(),L[a].shape); row+=[abs(T[q[0],0]),b[0,q[1]],(L[a][q]-L[a].min())/sV]
        out.append(row)
    return np.array(out)
def ginv(a,b,hK,H):
    r=np.sqrt(3)-2; z=np.sqrt(3)*r**np.abs(a-b)
    if H: z=z+np.sqrt(3)*r**(np.abs(a+b))   # tridiagonal 1/6,2/3 with corner 1/3: reflected solution
    return z/hK
if __name__=="__main__":
    mode=sys.argv[1]
    P={"menu":((30,100),(100,80),(300,15)),"cont":((30,40),(100,20))}[mode]
    jobs=[(mode,d,m,s,k) for d in D for m,k in P for s in range(4)]; jobs.sort(key=lambda j:-j[2])
    with Pool(4) as p:z=p.map(run,jobs,1)
    for d in D:
        for m,_ in P:
            o=np.vstack([x for x,j in zip(z,jobs) if j[1:3]==(d,m)]); g=o[:,:2]
            print(d,m,"n=%.1e reps=%d"%(6*m**3/D[d][2],len(o)),"| P(gap<=eta)/eta at .1 .25 .5:",[[float(round((g[:,c]<=e).mean()/e,2)) for e in(.1,.25,.5)] for c in range(1 if mode=="menu" else 2)])
            for l,nm in enumerate(("plain a=1","plain a=2","loo a=1","loo a=2")[:4 if mode=="menu" else 2]):
                T,b,R=o[:,2+3*l:5+3*l].T
                if mode=="menu": print("   %-10s same %.2f  regret/sqrtV %.3f"%(nm,(T==0).mean(),R.mean()))
                else: print("   %-10s |d mu| med %.2f 80%% %.2f, d origin med %.3f 80%% %.3f, both<.5,.25: %.2f, regret/sqrtV %.3f"%(nm,*np.quantile(T,[.5,.8]),*np.quantile(b,[.5,.8]),((T<.5)&(b<=.25)).mean(),R.mean()))
