# The formula against simulation (multinomial counts), for R with free origin / origin 0 and [0,inf) with f(0)>0.
# Densities: piecewise linear f0 plus, optionally, one sine wave of frequency nu on an interval I, slope amplitude r times the slope of f0,
# r<=1 (depth = depth of the resulting well in the risk, in units of gamma_n).  All gains are relative to the best fixed grid of the SAME family.
# Phi = the formula with the count of cells [m,m+1); model = max of independent N(0,V/3), one per cell, minus the excess risk.
import numpy as np, sys
from multiprocessing import Pool
CF=2**18
BASE={"R":(np.array([-1.,1,2]),np.array([0,2/3,0])),"half":(np.array([0.,3,5]),np.array([1,2,0])*2/13)}
WI={"R":(-1.,1.),"half":(1.,3.)}
def setup(dom,m0,rr,off):
    kx,ky=BASE[dom]; sl=np.diff(ky)/np.diff(kx); A=(sl**2*np.diff(kx)).sum(); R2=(np.diff(kx)*(ky[1:]**2+ky[1:]*ky[:-1]+ky[:-1]**2)/3).sum()
    a,z=WI[dom]; s=sl[0]; nu=m0+off; b=0.
    b=rr*s; A1=A+b*b*(z-a)/2; n=round(6*m0**3/A1)
    c=b/(2*np.pi*nu)
    Fk=np.r_[0,np.cumsum(np.diff(kx)*(ky[1:]+ky[:-1])/2)]
    def F(x):
        x=np.clip(x,kx[0],kx[-1]); i=np.clip(np.searchsorted(kx,x,'right')-1,0,len(sl)-1); t=x-kx[i]; y=np.clip(x,a,z)
        return Fk[i]+ky[i]*t+sl[i]*t*t/2+c*(np.cos(2*np.pi*nu*a)-np.cos(2*np.pi*nu*y))/(2*np.pi*nu)
    fw=np.linspace(a,z,400001); f=np.interp(fw,kx,ky)+c*np.sin(2*np.pi*nu*fw); R2=R2+np.trapezoid(f**2-np.interp(fw,kx,ky)**2,fw)
    return F,R2,A1,n,np.sqrt(R2*m0*np.log(m0))/n,kx[0],kx[-1],b*s*(z-a)/(2*np.pi**2*nu**2)/(np.sqrt(R2*m0*np.log(m0))/n)
def phi(ex,cell,m0):
    c=np.array([ex[cell==q].min() for q in np.unique(cell)]); s=np.sort(c); N=np.arange(1,len(s)+1)
    return max(0,(np.sqrt(4/3*np.log(N)/np.log(m0))-s).max()),c
def run(t):
    dom,m0,depth,off,seed,reps=t; r=np.random.default_rng([seed,m0,int(10*depth),int(2*off)]); F,R2,A,n,g,lo,hi,b=setup(dom,m0,depth,off)
    st=.1 if dom=="R" else .05; OF=8 if dom=="R" else 1; w=3*m0**.75; mu=np.arange(round((m0-min(.6*m0,w))/st),round((m0+min(1.2*m0,1.2*w))/st))*st
    x=np.linspace(lo,hi,CF+1); Fx=F(x); p=np.clip(np.diff(Fx),0,None); p/=p.sum()
    C=[np.r_[0,np.cumsum(r.multinomial(n,p))]/n for _ in range(reps)]; ph=np.arange(OF)/OF
    M=np.empty((len(mu),OF)); L=np.empty((reps,)+M.shape)
    for i,q in enumerate(mu):
        J=np.arange(int(np.floor(lo*q))-1,int(np.ceil(hi*q))+2); e=(J[None]+ph[:,None])/q; P=np.diff(F(e)); pp=q*(P*P).sum(1); M[i]=R2-pp+(q-pp)/n
        for a in range(reps): Q=np.diff(np.interp(e,x,C[a])); L[a,i]=R2-pp+q*((Q-P)**2).sum(1)
    fam={"free":np.ones_like(M,bool)} if OF>1 else {}
    z=np.zeros_like(M,bool); z[:,0]=1; fam["origin 0"]=z; z=z.copy(); z[:,0]=np.abs(mu-np.round(mu))<1e-9; fam["menu"]=z
    cell=np.floor(np.repeat(mu[:,None],OF,1)+1e-9); out={}; rm=np.random.default_rng(1)
    for k,s in fam.items():
        inf=M[s].min(); ph_,c=phi((M[s]-inf)/g,cell[s],m0); sg=np.sqrt(2/3/np.log(m0))
        out[k]=(ph_,(sg*rm.standard_normal((4000,len(c)))-c).max(1).mean(),(inf-M.min())/g,(inf-L[:,s].min(1))/g,np.array([ (M-L[a])[np.unravel_index(np.where(s,M,9e9).argmin(),M.shape)]/g for a in range(reps)]),b)
    return out
if __name__=="__main__":
    cf=[(d,m,dp,o) for m in (60,300) for d,dp,o in (("R",0,0),("R",1,0),("half",0,0),("half",1,.5),("half",1,0))]
    jobs=[c+(s,25 if c[1]==60 else 6) for c in cf for s in range(8)]; jobs.sort(key=lambda j:-j[1]*(3 if j[0]=="R" else 1))
    with Pool(4) as P: z=P.map(run,jobs,1)
    print("%-5s %4s %5s %4s %-9s %6s %6s %8s %14s"%("dom","m0","depth","off","family","Phi","model","inf-inf*","gain (s.e.)"))
    for c in cf:
        o=[q for q,j in zip(z,jobs) if j[:4]==c]
        for k in o[0]:
            v=np.concatenate([q[k][3]-q[k][4] for q in o]); print("%-5s %4d %5.2f %4.1f %-9s %6.3f %6.3f %8.3f %7.3f (%.3f)"%(c[:2]+(o[0][k][5],c[3],k)+o[0][k][:3]+(v.mean(),v.std()/len(v)**.5)))
