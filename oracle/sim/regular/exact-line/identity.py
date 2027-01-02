"""Identity (7): C0(G) - L(G) - [2a + 2xi(e0-(e0)_G) + 2xi(Pi(f-f_G)) + 2T0_G + (2/n)U(K_G)] is the same for all grids,
and C(G) - C0(G) = -(2/n^2) sum K_G(X_i,X_i) with the bound (8) on the mean of the diagonal part. Normal density on R."""
import numpy as np
rng=np.random.default_rng(3); n=60; X=rng.standard_normal(n); d=.5; kn=np.arange(-20,21)*d
q=2**19; Z=10; x=(np.arange(q)+.5)/q*2*Z-Z; dx=2*Z/q; f=np.exp(-x*x/2)/np.sqrt(2*np.pi); f/=f.sum()*dx
hat=lambda y:np.maximum(0,1-abs(np.asarray(y)[:,None]-kn)/d)
Gm=d*(np.diag(np.full(41,2/3))+np.diag(np.full(40,1/6),1)+np.diag(np.full(40,1/6),-1)); Gm[0,0]=Gm[-1,-1]=d/3
W=np.linalg.inv(np.linalg.cholesky(Gm)).T            # phi = hat @ W orthonormal
idx=np.clip(((X+Z)/dx).astype(int),0,q-1); X=x[idx]    # put the sample on the lattice, so every average is exact there
H=hat(x)@W; P=lambda F:(f*F.T).sum(-1)*dx; PF=H@((H*f[:,None]).sum(0)*dx); e0=PF-f; out=[]
for mu,b in((4,0),(5.3,.3),(7.7,.8),(6,.5)):
    j=np.floor(mu*x-b).astype(int); j-=j.min(); m=j.max()+1; c=np.bincount(j,minlength=m)
    av=lambda F:(np.bincount(j,F,m)/c)[j]
    fG=av(f); cn=np.bincount(j[idx],minlength=m); fh=(cn/n/(c*dx))[j]; L=((fh-f)**2).sum()*dx
    Hav=np.stack([av(H[:,l]) for l in range(41)],1); psi=H-Hav
    K=Hav[idx]@H[idx].T; off=K.sum()-np.trace(K); C0=(fh**2).sum()*dx-2/n**2*off
    a=((f-fG)*(e0-av(e0))).sum()*dx; xi=lambda F:F[idx].mean()-(F*f).sum()*dx
    pr=H@(H.T@(f-fG)*dx); ce=lambda F:F[idx]-(F*f[:,None]).sum(0)*dx
    k0=ce(psi)@ce(H).T; T0=(k0.sum()-np.trace(k0))/n/(n-1); R=2*a+2*xi(e0-av(e0))+2*xi(pr)+2*T0+2/n*off/n/(n-1)
    out.append((C0-L-R)); print(mu,b,"C0-L %.6f  remainder %.6f  c_n %.9f"%(C0-L,R,out[-1]))
print("spread of c_n %.1e"%np.ptp(out))
