# Menu of integers 1/h against all widths, origin 0, density on [0,inf) with f(0)>0: the exact risk and the formula at m0 near N.
# A: wave of frequency N+1/2 on [1,3].  B: wave of frequency N on [2,3] plus a flat lens at 1+1/(2N), which no integer 1/h sees.
import numpy as np
from gain import phi
from lens import cut
from multiprocessing import Pool
kx=np.array([0.,3,5]); ky=np.array([1,2,0])*2/13; sl=np.diff(ky)/np.diff(kx); A=(sl**2*np.diff(kx)).sum(); R0=(np.diff(kx)*(ky[1:]**2+ky[1:]*ky[:-1]+ky[:-1]**2)/3).sum()
Fk=np.r_[0,np.cumsum(np.diff(kx)*(ky[1:]+ky[:-1])/2)]
def M(t):  # const + risk, for one mu
    mu,N,n,wv,k=t; e=np.arange(int(5*mu)+2)/mu; x=np.minimum(e,5); i=np.where(x<3,0,1); s=x-kx[i]; F=Fk[i]+ky[i]*s+sl[i]*s*s/2
    if wv:
        a,z,nu,b=wv; F=F-b*(np.cos(2*np.pi*nu*np.clip(x,a,z))-np.cos(2*np.pi*nu*a))/(2*np.pi*nu)**2
    if k: F=F+k*cut(N*(x-1)-.5,.125,.25)
    p=np.diff(F); return mu/n+R0-mu*(p*p).sum()
if __name__=="__main__":
    print("ex      N   Phi all  Phi menu  model all  model menu  (inf menu-inf all)/gamma_n")
    with Pool(4) as P:
        for N in (1000,8000):
            for ex in "0AB":
                b=0 if ex=="0" else sl[0]*(1 if ex=="A" else .5); wv=None if ex=="0" else ((1,3,N+.5,b) if ex=="A" else (2,3,N,b)); L=0 if ex!="B" else 1
                n=round(6*N**3/A); g=np.sqrt(R0*N*np.log(N))/n; k=np.sqrt(.12/n)*L; w=min(int(3*N**.75),.45*N)
                mu=np.arange(round((N-w)*10),round((N+(1.6*w if L else w))*10))/10; m=np.array(P.map(M,[(q,N,n,wv,k) for q in mu],64))
                it=np.arange(len(mu))[np.abs(mu-np.round(mu))<1e-9]; o=[]; r=np.random.default_rng(0)
                for s in (slice(None),it):
                    f,c=phi((m[s]-m[s].min())/g,np.floor(mu[s]+1e-9),N); o.append((f,(np.sqrt(2/3/np.log(N))*r.standard_normal((2000,len(c)))-c).max(1).mean()))
                print("%-2s %6d %8.3f %8.3f %9.3f %10.3f %12.3f"%(ex,N,o[0][0],o[1][0],o[0][1],o[1][1],(m[it].min()-m.min())/g),flush=True)
