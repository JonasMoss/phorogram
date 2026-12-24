# Check of Lemmas 2, 3 and 8 of many-knots-rate.md by an exact dynamic program over pairs of knots.
# Path: empirical process of n points of the density f, menu of G cells, flags put at random.
import numpy as np
rng=np.random.default_rng(1)
def dens(kind):
    t=np.linspace(0,1,200001)
    f={0:.5+t,1:1+.9*np.sin(9*t),2:np.maximum(t-.4,0)+.02}[kind]
    f=f/f.mean(); F=np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2)])/200000; F2=np.concatenate([[0],np.cumsum((f[1:]**2+f[:-1]**2)/2)])/200000
    return t,f,F/F[-1],F2
def best(E,F,F2,G,p,chi):
    # states (i,k): last bin is (i,k]; the tax of i is known when the bin after it is chosen
    g=np.arange(G+1)/G
    w=g[None,:]-g[:,None]
    with np.errstate(all='ignore'):
        fb=(F[None,:]-F[:,None])/w; D=E[None,:]-E[:,None]
        L=F2[None,:]-F2[:,None]-(F[None,:]-F[:,None])**2/w+D**2/w
        c=L+p*p/w
    V=np.full((G+1,G+1),np.inf); P=np.zeros((G+1,G+1),int)
    for k in range(1,G+1):
        V[0,k]=c[0,k]
        for i in range(1,k):
            q=V[:i,i]+p*chi[i]*abs(fb[i,k]-fb[:i,i]); a=int(np.argmin(q)); V[i,k]=q[a]+c[i,k]; P[i,k]=a
    i=int(np.argmin(V[:G,G])); val=V[i,G]; ks=[G,i]
    while ks[-1]>0: ks.append(P[ks[-1],ks[-2]])
    ks=ks[::-1]
    return val,ks,fb,D/np.where(w==0,1,w),L
y0=9;r1=0;r2=0;r3=0;r4=0;m=0
for rep in range(240):
    kind=rep%3; t,f,F,F2=dens(kind); n=int(rng.integers(20,3000)); G=36; p=(1/(G*n))**.5*rng.choice([.3,1,2])
    idx=np.arange(G+1)*200000//G; Fg=F[idx]; F2g=F2[idx]
    X=np.interp(rng.random(n),F,t); E=np.searchsorted(np.sort(X),t[idx],side='right')/n-Fg; E[0]=E[-1]=0
    chi=(rng.random(G+1)<.4)*1.; chi[0]=chi[-1]=0
    val,ks,fb,s,L=best(E,Fg,F2g,G,p,chi)
    for a,k,b in zip(ks,ks[1:],ks[2:]):
        kf=abs(fb[k,b]-fb[a,k]); kap=abs(s[k,b]-s[a,k]); x=(k-a)*(b-k)/(b-a)/G
        y0=min(y0,x*kf/p); r1=max(r1,kap/kf); m+=1
    V=np.abs(np.diff(f)).sum(); r2=max(r2,max(abs(s[a,b]) for a,b in zip(ks,ks[1:]))/(4*V))
    v0=best(E,Fg,F2g,G,0.,chi*0)[0]; r3=max(r3,(val-v0)/(p*p+(2+4*3**.5)*V*p))
    # comparison with a second path that differs in a window around a flagged knot
    for a,k,b in zip(ks,ks[1:],ks[2:]):
        R=min(k-a,b-k)-1
        if chi[k]==0 or R<1: continue
        E2=E.copy(); 
        for q in range(k-R+1,k+R):
            if q!=k: E2[q]+=p*rng.normal()*rng.choice([.2,1,3])
        chi2=chi.copy(); chi2[k-R:k+R+1]=(rng.random(2*R+1)<.4); chi2[0]=chi2[-1]=0; chi2[k]=0
        v2,k2,fb2,s2,_=best(E2,Fg,F2g,G,p,chi2); H=np.abs(E-E2).max()
        lam=sum(abs(fb2[l,j]-fb2[i,l]) for i,l,j in zip(k2,k2[1:],k2[2:]) if abs(l-k)<=R)
        r4=max(r4,abs(fb[k,b]-fb[a,k])*p/((p+4*H+4*H*H/p)*lam) if lam>0 else 9)
print("knots",m,"least y (claim >= 1/2)",y0," largest |kappa|/|kappa_f| (claim <= 2)",r1)
print("largest slope/(4V) (claim <= 1)",r2," price ratio (claim <= 1)",r3," Lemma 8 ratio (claim <= 1)",r4)
