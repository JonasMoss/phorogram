import numpy as np
from math import erf,log2,pi,sqrt
rng=np.random.default_rng(1)
def Phi(x): return np.array([.5*(1+erf(v/sqrt(2))) for v in np.atleast_1d(x)])
def fit(c,lam,weighted):
    """c: finest counts (2^k). returns (starts,ends) of leaves. literal Engel: R=[(d^2-lam n)]_+ + R1+R2, keep iff R>0.
    weighted: proper squared-error pruning, R=[(d^2-lam n)+2(R1+R2)]_+"""
    k=int(log2(len(c))); lev=[c.astype(float)]; R=np.zeros(len(c)); keep=[None]*(k+1)
    for l in range(k-1,-1,-1):
        a=lev[0]; n=a[::2]+a[1::2]; d=a[::2]-a[1::2]; s=R[::2]+R[1::2]
        R=np.maximum(d*d-lam*n+2*s,0) if weighted else np.maximum(d*d-lam*n,0)+s
        keep[l]=R>0; lev.insert(0,n)
    out=[]; act=np.array([0])
    for l in range(k+1):
        kp=keep[l][act] if l<k else np.zeros(len(act),bool)
        w=2**(k-l); lf=act[~kp]; out+= [(i*w,w,lev[l][i]) for i in lf]
        a=act[kp]; act=np.concatenate([2*a,2*a+1])
    return np.array(out,float)
def run(den,n,k,lam,w,reps):
    m=2**k; g=np.linspace(0,1,m+1)
    if den=='norm': F=Phi((g-.5)*6); f2=6/(2*sqrt(pi))
    if den=='unif': F=g; f2=1.
    if den=='lin': F=(g+g*g)/2; f2=13/12
    L=[];B=[]
    for _ in range(reps):
        x=(rng.normal(size=n)/6+.5) if den=='norm' else rng.random(n) if den=='unif' else (-1+np.sqrt(1+8*rng.random(n)))/2
        c=np.histogram(x,g)[0]; o=fit(c,lam,w); i=o[:,0].astype(int); W=o[:,1]/m; h=o[:,2]/n/W
        P=F[i+o[:,1].astype(int)]-F[i]; L.append((h*h*W).sum()-2*(h*P).sum()+f2); B.append(len(o))
    return np.mean(L),np.mean(B)
if __name__=="__main__":
    J=np.mean((.5+(np.arange(100000)+.5)/1e5)**(2/3))
    print("n,k,rule,lambda,loss,bins,c   (f=1/2+x, c = n^(2/3) loss / J)")
    for n,r in((1000,200),(10000,60),(100000,20),(1000000,5)):
        for k in(int(log2(n)),round(log2(n)/2)):
            for lam,w in((2,0),(2,1),(6,1)):
                a,b=run('lin',n,k,lam,w,r)
                print(f"{n},{k},{'pruned' if w else 'engel'},{lam},{a:.4f},{b:.0f},{a*n**(2/3)/J:.2f}")
    print("k, then loss at n=25,50,100,250,500,1000 for Engel's Gaussian density; his Table 1, first column: .4472 .2507 .1729 .0961 .0599 .0359")
    for k in range(3,8): print(k,*["%.4f"%run('norm',n,k,2,0,300)[0] for n in(25,50,100,250,500,1000)])
