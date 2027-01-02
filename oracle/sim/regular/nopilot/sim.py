# usage: sim.py density m0 reps seed.   gains in units of gamma_n, against the best fixed grid on the menu (paired)
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import sys,numpy as np
from scipy.stats import norm
from scipy.linalg import solveh_banded
from rho import best
P2=norm.pdf; Q=norm.cdf
D={ # cdf, pdf, lo, hi, bounded?
"normal":(Q,P2,-6.5,6.5,0),
"beta22":(lambda x:x*x*(3-2*x),lambda x:6*x*(1-x),0,1,1),
"tent":(lambda x:.2*x+.8*np.where(x<.4,x*x/.4,1-(1-x)**2/.6),lambda x:.2+1.6*np.where(x<.4,x/.4,(1-x)/.6),0,1,1),
"bimodal":(lambda x:.6*Q(x/.5+2)+.4*Q((x-1)/.35),lambda x:.6*2*P2(x/.5+2)+.4*P2((x-1)/.35)/.35,-4.3,3.4,0)}
KS=(1,2,4)
def setup(d,m0):
    F,f,lo,hi,b=D[d]; x=np.linspace(lo,hi,2000001); y=f(x); dx=x[1]-x[0]
    R=np.sum((y[1:]**2+y[:-1]**2)/2)*dx; A=np.sum(np.diff(y)**2)/dx; r=np.sum(((y[1:]-y[:-1])/dx)**2*(y[1:]+y[:-1])/2)*dx/(A*R)
    return F,lo,hi,b,R,A,r,6*m0**3/A
def lagw():
    W={}
    W["BCV"]=(np.array([.5]),6.); W["lag2 a=1"]=(best(2,1),1.); 
    for K in(3,4,6,8): W["lag%d a=1"%K]=(best(K,1),1.)
    W["lag4 a=3"]=(best(4,3),3.); W["lag2 free"]=(best(2),12*(best(2)*[1,4]).sum())
    return W
def main(d,m0,reps,seed,wide=True):
    F,lo,hi,bd,R,A,r,n=setup(d,m0); g=np.sqrt(R*m0*np.log(m0))/n; rng=np.random.default_rng([seed,m0])
    n=int(round(n)); L3=n**(1/3)
    ms=np.arange(max(2,int(np.ceil(L3/np.log(n)))),int(min(4*m0,L3*np.log(n)))+1) if wide else np.arange(int(m0-min(.6*m0,3*m0**.75)),int(m0+3.5*m0**.75))
    ed=[np.arange(int(np.floor(lo*m)),int(np.ceil(hi*m))+1)/m for m in ms]
    fine=np.linspace(ed[0][0] if not bd else 0,ed[0][-1] if not bd else 1,40001)
    U=np.unique(np.round(np.concatenate(ed+[fine]),13)); FU=F(U); FU[0]=0; FU[-1]=1
    ix=[np.searchsorted(U,np.round(e,13)) for e in ed]; p=np.diff(FU); p=np.maximum(p,0); p/=p.sum(); C0=np.r_[0,np.cumsum(p)]
    pj=[np.diff(C0[i]) for i in ix]; pp=np.array([m*(q@q) for m,q in zip(ms,pj)])
    M=R-pp+(ms-pp)/n; im=M.argmin(); mid=(U[1:]+U[:-1])/2
    W=lagw(); names=["hindsight","LSCV","energy (own A)","A known","8n rule","plug-in A(m/1.5)"]+list(W)+["spline c=%d"%c for c in KS]+["spline c=%d corr"%c for c in KS]+["intrinsic c=%d corr"%c for c in KS]
    # splines
    SP=[]
    for c in KS:
        dl=c*n**-.25; 
        if bd: K=int(np.ceil(1/dl)); dl=1/K; kn=np.arange(K+1)*dl
        else: kn=np.arange(int(np.floor(U[0]/dl))-1,int(np.ceil(U[-1]/dl))+2)*dl
        nk=len(kn); Bd=np.zeros((2,nk)); Bd[1]=2*dl/3; Bd[1,[0,-1]]=dl/3; Bd[0,1:]=dl/6
        def loc(z,kn=kn,dl=dl,nk=nk):
            u=(z-kn[0])/dl; j=np.clip(u.astype(int),0,nk-2); return j,u-j
        SP.append((c,dl,nk,Bd,loc(mid),loc(U)))
    out=np.zeros((reps,len(names))); sel=np.zeros((reps,len(names)))
    for a in range(reps):
        cnt=rng.multinomial(n,p); C=np.r_[0,np.cumsum(cnt)]; q=cnt/n; N=[np.diff(C[i]).astype(float) for i in ix]
        T0=np.array([m*(v@v) for m,v in zip(ms,N)])/n**2
        T0u=T0-ms/n
        L=T0-2*np.array([m*(v@w) for m,v,w in zip(ms,N,pj)])/n+R
        crit=[L,2*ms/n-T0*(n+1)/(n-1)]
        S=np.zeros((9,len(ms)))  # S_l = half mean squared lag difference
        for l in range(1,9): S[l]=[ .5*m*np.sum((v[l:]-v[:-l])**2) if bd else .5*m*(2*(v@v)-2*(v[l:]@v[:-l])) for m,v in zip(ms,N)]
        S/=n**2; h=1/ms
        Ah=(2*S[1]-2*ms/n)/h**2
        # energy with a smooth estimate of A: lag-2 energy at m0-scale chosen by LSCV-free fixed point: median over grids within 1.5 of the 8n solution
        ml=ms[crit[1].argmin()]; G=np.where((ms*3>=ml)&(ms<=3*ml),0,1e9)  # guard: within a factor 3 of the LSCV choice
        QV=2*S[1]*h*n; i8=(np.abs(QV-8)+G).argmin()   # sum (dN)^2 = 8 n
        near=(G==0)&(ms>ms[i8]/1.3)&(ms<ms[i8]*1.3); Abar=Ah[near].mean()
        crit+=[T0+Abar*h*h/6,T0+A*h*h/6,np.abs(QV-8),np.abs(ms-(max(Abar,1e-9)*n/6)**(1/3))]
        for k,(b,al) in W.items():
            crit.append(sum(2*b[l-1]*S[l] for l in range(1,len(b)+1))+(al-1)*ms/n)
        plain=[];corr=[];intr=[]
        for c,dl,nk,Bd,(j,v),(jU,vU) in SP:
            b=np.bincount(j,q*(1-v),nk)+np.bincount(j+1,q*v,nk); co=solveh_banded(Bd,b)
            I=np.r_[0,np.cumsum((co[1:]+co[:-1])*dl/2)]; GU=I[jU]+dl*(co[jU]*vU+(co[jU+1]-co[jU])*vU*vU/2)
            kr=T0-2*np.array([m*(v1@np.diff(GU[i])) for m,v1,i in zip(ms,N,ix)])/n; plain.append(kr)
            c1=6*(3**.5-1); cc=np.where(h<1.0*dl,h*h/6*c1/(n*dl**3),dl*dl/6*c1/(n*dl**3)); corr.append(kr-cc)
            # intrinsic: integrals of hats over bins
            I1=np.zeros(len(ms))
            for t,(m,v1,i) in enumerate(zip(ms,N,ix)):
                # int fhat phi_l via cumulative: P(x)=int^x fhat linear interp. use second antiderivative at knots
                e=U[i]; H=v1*m/n; c2=np.r_[0,np.cumsum(H)/m]; c3=np.r_[0,np.cumsum((c2[1:]+c2[:-1])/(2*m))]
                kk=np.arange(nk)*dl+KN0[c]; s=np.clip((kk-e[0])*m,0,len(v1)); jj=np.minimum(s.astype(int),len(v1)-1); w=(s-jj)/m
                V=c3[jj]+c2[jj]*w+H[jj]*w*w/2+np.where(kk>e[-1],(kk-e[-1])*c2[-1],0)
                dV=np.diff(V)/dl; Fk=c2[jj]+H[jj]*w
                bb=np.r_[dV,Fk[-1]]-np.r_[Fk[0],dV]; I1[t]=bb@solveh_banded(Bd,bb)
            intr.append(T0-I1-cc/2)
        crit+=plain+corr+intr
        crit=[z+G if 1<t and 'spline' not in names[t] and names[t]!='A known' else z for t,z in enumerate(crit)]
        k=[int(np.argmin(z)) for z in crit]; out[a]=[(L[im]-L[i])/g for i in k]; sel[a]=ms[k]/m0
    return names,out,sel,r,n
KN0={}
def knots(d,m0):
    F,lo,hi,bd,R,A,r,n=setup(d,m0); n=int(round(n)); L3=n**(1/3); m=max(2,int(np.ceil(L3/np.log(n))))
    for c in KS:
        dl=c*n**-.25
        KN0[c]=0. if bd else (int(np.floor(int(np.floor(lo*m))/m/dl))-1)*dl
if __name__=="__main__":
    d,m0,reps,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); knots(d,m0)
    names,o,s,r,n=main(d,m0,reps,seed,m0<100); np.savez("out/%s_%d_%d.npz"%(d,m0,seed),o=o,s=s,names=names,r=r,n=n)
    print(d,m0,"n=%.2e r=%.3f"%(n,r))
    for i,k in enumerate(names): print("%-22s %6.3f (%.3f)  m/m0 mean %.2f sd %.2f max %.1f min %.1f"%(k,o[:,i].mean(),o[:,i].std()/reps**.5,s[:,i].mean(),s[:,i].std(),s[:,i].max(),s[:,i].min()))
