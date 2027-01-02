import numpy as np
PF={'lin':lambda x:x+.8*(x*x-x),'tent':lambda x:np.where(x<.5,.4*x+1.2*x*x,1-(.4*(1-x)+1.2*(1-x)**2))}
import numpy as np
# Theorem 5: mean of ||Pi zeta_G||^2, HS norm, deterministic part, on [0,1], in units of gamma_n
def go(name,m0,c=1.):
    if name=='lin': f=lambda x:1+1.6*(x-.5);d=lambda x:1.6+0*x
    else: f=lambda x:.4+2.4*np.minimum(x,1-x);d=lambda x:np.where(x<.5,2.4,-2.4)
    N=200000;x=(np.arange(N)+.5)/N;fx=f(x);A=np.mean(d(x)**2);n=6*m0**3/A
    nf=np.mean(fx**2)**.5;g=nf*np.sqrt(m0*np.log(m0))/n
    k=int(round(n**.25/c));k+=k%2==0
    Mt=(np.diag(np.r_[1,2*np.ones(k-1),1])*2+np.diag(np.ones(k),1)+np.diag(np.ones(k),-1))/(6*k)
    Mi=np.linalg.inv(Mt)
    kn=np.arange(k+1)/k
    def hatint(e): # averages of hat functions on bins, exact via primitives
        H=lambda t:np.where(t<-1,0,np.where(t<0,(t+1)**2/2,np.where(t<1,1-(1-t)**2/2,1)))
        P=H((e[:,None]-kn[None])*k)/k
        return np.diff(P,axis=0)/np.diff(e)[:,None]
    r=[]
    for m in np.unique(np.round(m0+m0**.75*np.linspace(-1,1,21)).astype(int)):
        e=np.arange(m+1)/m;B=hatint(e)
        idx=np.minimum((x*m).astype(int),m-1);p=np.diff(PF[name](e))
        fg=p*m
        kd=np.einsum('ij,jk,ik->i',B,Mi,B)
        b=B.T@p; pn=b@Mi@b
        mean=(kd@p-pn)/n
        K=B@Mi@B.T; hs=np.sqrt(2*(p@(K**2)@p))/n
        det=np.sum(fg**2)/m-pn-A/12/m**2
        r.append((m,mean,hs,det))
    r=np.array(r)
    print(name,m0,'n=%.2g k=%d'%(n,k),'range/gamma: mean %.4f det %.4f ; sd fluct %.4f'%(np.ptp(r[:,1])/g,np.ptp(r[:,3])/g,r[:,2].max()/g))
for nm in('lin','tent'):
    for m0 in(100,400,1600): go(nm,m0)
