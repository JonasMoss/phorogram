"""Rules on [0,1] with N_j = n p_j + sqrt(n) Delta_j W (Brownian counts, as after KMT), all grids of a window, same path.
Prints gain/gamma_n, share of hindsight, and the selection ratio  -E Dt(Ghat)/s_D : -E Zt(Ghat)/s_Z  against rho.
usage: sim_rules.py m0 reps density"""
import sys,numpy as np
from scipy.linalg import solveh_banded
m0=int(sys.argv[1]);reps=int(sys.argv[2]);dens=sys.argv[3]
rng=np.random.default_rng(m0+reps)
if dens=="beta": F=lambda x:3*x**2-2*x**3;A=12.;f2=1.2;r=None;fx=lambda x:6*x*(1-x);d1=lambda x:6-12*x
else: F=lambda x:x+.8*(x*x-x);A=2.56;fx=lambda x:1+1.6*(x-.5);d1=lambda x:0*x+1.6;f2=1+2.56/12
g=(np.arange(200000)+.5)/200000;r=np.mean(d1(g)**2*fx(g))/(A*f2)
n=6*m0**3/A;gam=np.sqrt(f2*m0*np.log(m0))/n;V=2*f2*m0/n**2
w=int(2.5*m0**.75);ms=np.arange(max(m0-w,m0//2),m0+w+1)
E=[np.arange(m+1)/m for m in ms];allx=np.unique(np.concatenate(E));idx=[np.searchsorted(allx,e) for e in E]
P=[np.diff(F(e)) for e in E];sd=np.sqrt(np.diff(F(allx)))
bias=np.array([f2-m*(p**2).sum() for m,p in zip(ms,P)])
M0=ms/n+bias
def best(K):
    S=sum((2*l+1)**2 for l in range(1,K+1));a=np.array([-((K+1)**2-l*l)/S for l in range(1,K+1)]);return np.r_[-2*a.sum(),a]
rules={"LSCV":(np.array([-1.]),0),"energy":(np.array([1.]),2*A),"BCV":(np.array([2.,-1]),0),"K=2":(best(2),0),"K=4":(best(4),0),"ownA":(np.array([4/3,-1/6]),0)}
def rho(a):
    e=np.append(a,0);s=e[0]+2*e[1:].sum();sz=np.sqrt(((np.diff(e)**2).sum()+3*r*s*s)/3);return (e[0]-e[1])/3/sz/np.sqrt(1/3),sz
nk=int(2*n**.25);dl=1/nk
ab=np.zeros((2,nk+1));ab[1]=2*dl/3;ab[1,[0,-1]]=dl/3;ab[0,1:]=dl/6
kn=np.arange(nk+1)/nk
def spl(m,v):          # ||v||^2-||Pi v||^2 for a step function v on m bins
    G1=np.r_[0,np.cumsum(v)/m];G2=np.r_[0,np.cumsum(G1[:-1]/m+v/(2*m*m))]
    j=np.minimum((kn*m+1e-9).astype(int),m-1);u=kn-j/m;Y=G2[j]+G1[j]*u+v[j]*u*u/2
    b=np.empty(nk+1);b[1:-1]=(Y[2:]-2*Y[1:-1]+Y[:-2])/dl;b[0]=(Y[1]-Y[0])/dl;b[-1]=G1[-1]-(Y[-1]-Y[-2])/dl
    return (v*v).sum()/m-b@solveh_banded(ab,b)
names=list(rules)+["spline"];res={k:[] for k in names+["hind"]};sel={k:[] for k in names}
ZZ={k:np.zeros(len(ms)) for k in rules}
for _ in range(reps):
    W=np.r_[0,np.cumsum(rng.standard_normal(len(sd))*sd)];W-=W[-1]*F(allx)
    D=np.empty(len(ms));C={k:np.empty(len(ms)) for k in names}
    for i,m in enumerate(ms):
        x=np.diff(W[idx[i]])/np.sqrt(n);q=P[i]+x
        D[i]=m*(x@x)-m/n
        T0=m*(q@q);S=[0]+[m/2*((q[l:]-q[:-l])**2).sum() for l in range(1,5)]
        for k,(a,B) in rules.items():
            s=a[0]+2*a[1:].sum();al=B/A-s-12*sum(l*l*a[l] for l in range(1,len(a)))
            C[k][i]=s*T0-2*sum(a[l]*S[l] for l in range(1,len(a)))+(al-a[0])*m/n+B/(12*m*m)
        C["spline"][i]=spl(m,q*m)
    L=M0+D;Dt=D-D.mean();res["hind"].append((M0.min()-L.min())/gam)
    for k in names:
        i=C[k].argmin();res[k].append((M0.min()-L[i])/gam)
        if k!="spline":
            a,B=rules[k];s=a[0]+2*a[1:].sum();al=B/A-s-12*sum(l*l*a[l] for l in range(1,len(a)))
            sz=rho(a)[1];ZZ[k]+=C[k]-al*M0;Z=C[k]-al*M0;c0=Z.mean();sel[k].append((-Dt[i]/np.sqrt(V/3),-(Z[i]-c0)/(sz*np.sqrt(V)),i,sz*np.sqrt(V)))
print(dens,"m0",m0,"n %.2g"%n,"r %.3f"%r,"grids",len(ms),"reps",reps)
h=np.mean(res["hind"]);print("hindsight %.3f (%.3f)"%(h,np.std(res["hind"])/reps**.5))
for k in names:
    v=np.array(res[k]);t="%-7s gain %.3f (%.3f) share %.3f"%(k,v.mean(),v.std()/reps**.5,v.mean()/h)
    if k!="spline":
        zb=ZZ[k]/reps;zb-=zb.mean();Y=np.array(sel[k]);q=(Y[:,0].mean(),(Y[:,1]+zb[Y[:,2].astype(int)]/Y[:,3]).mean());t+="  selection ratio %.3f  rho %.3f"%(q[0]/q[1],rho(rules[k][0])[0])
    print(t)
