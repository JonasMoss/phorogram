"""Numerical checks for spaces-and-rates.md. A few seconds. V_p is exact for bins on the grid."""
import numpy as np
def Vp(g,p,N=None):
    """sup over disjoint families of grid intervals of omega^p |I|^(1-p), exact on the grid"""
    G=len(g); h=1/G
    A=np.r_[0,np.cumsum(g)]*h; B=np.r_[0,np.cumsum(g*g)]*h
    F=np.zeros(G+1); idx=np.arange(G+1)
    for t in range(1,G+1):
        L=(t-idx[:t])*h
        b2=np.maximum(B[t]-B[:t]-(A[t]-A[:t])**2/L,0); b2[b2<1e-13]=0
        F[t]=max(F[t-1],(F[:t]+b2**(p/2)*L**(1-1.5*p)).max())
    return F[G]
G=3840
print("stretch lemma: V_p/a^p versus bound 3S/w^p+2")
for p in (.3,.5,2/3,.8,1):
    for c in (4,16):          # grid points per cell
        w=c/G; k=max(2,2*int(np.ceil(w**(p-1)/2))); k=min(k,G//c)
        for rnd in (0,1):
            rng=np.random.default_rng(1)
            s=rng.choice([-1,1],k//2) if rnd else np.ones(k//2)
            pat=np.repeat(np.c_[s,-s].ravel(),c); g=np.zeros(G); o=(G-len(pat))//2; g[o:o+len(pat)]=pat
            S=k*w; print(f"{p:.2f} w={w:.4f} rnd={rnd} V={Vp(g,p):.2f} bound={3*S/w**p+2:.2f}")
print("convexity: one bump / average of N, old height and new height")
for p in (.4,.5,2/3,.8):
    for N in (8,32,128):
        c=G//N; x=(np.arange(c)+.5)/c; hat=1-abs(2*x-1)
        one=np.zeros(G); one[G//2:G//2+c]=hat; av=np.tile(hat,N)/N
        a,b=Vp(one,p),Vp(av,p); H0=N**((1-p)/p); H=N**min((1-p)/p,.5)
        print(f"{p:.2f} N={N} old: one {H0**p*a:.2f}  avg {H0**p*b:.2f} | new: one {H**p*a:.2f} avg {H**p*b:.2f}")
# best bins in hindsight on the stretch, p=1/2, w=1/n: n^p E L_* should stay away from 0
rng=np.random.default_rng(0)
p=.5;a=.5;r=8
for n in (100,400,1600,6400):
    w=1/n; k=6*int(np.ceil(w**(p-1)/6)); pad=60*r
    sg=np.r_[np.zeros(pad),np.repeat(np.tile([1,-1],k//2),r),np.zeros(pad)]; f=1+a*sg; G=len(f); h=w/r
    res=[]
    for _ in range(20):
        N=np.r_[0,np.cumsum(rng.poisson(n*f*h))]; A=np.r_[0,np.cumsum(f)]*h;B=np.r_[0,np.cumsum(f*f)]*h
        F=np.zeros(G+1)
        for t in range(1,G+1):
            L=(t-np.arange(t))*h; H=(N[t]-N[:t])/(n*L)
            F[t]=(F[:t]+B[t]-B[:t]-2*H*(A[t]-A[:t])+H*H*L).min()
        res.append(F[G])
    S=k*w; print(n,"L*/S",np.mean(res)/S, "proved", 2*a*a/6*np.exp(-6))
