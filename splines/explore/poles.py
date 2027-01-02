"""Exact mean loss before the data of smooth splines of order s (histogram s=1, continuous linear s=2, C1 quadratic s=3)
for f(x)=(1+a)x^a on [0,1]. Equal knots against knots (j/m)^kappa. Best m (and kappa) for each n.
Mean loss = |f-Pf|^2 + (1/n)(tr G^-1 M_f - |Pf|^2), P = L2 projection on the spline space."""
import numpy as np, sys
GX,GW=np.polynomial.legendre.leggauss(30);GX=(GX+1)/2;GW=GW/2
def parts(s,a,t):
    m=len(t)-1;q=1/8;A,B=t[:-1,None]**q,t[1:,None]**q
    u=A+GX*(B-A);x=u**(1/q);w=GW*(B-A)*u**(1/q-1)/q
    f=(1+a)*x**a;T=np.r_[np.zeros(s-1),t,np.ones(s-1)];i=np.arange(m)[:,None]+s-1
    N=[np.ones_like(x)]                       # de Boor recursion on each cell
    for k in range(1,s):
        new=[0]*(k+1)
        for r in range(k):
            lo,hi=T[i+r+1-k],T[i+r+1];z=N[r]/(hi-lo);new[r]=new[r]+(hi-x)*z;new[r+1]=new[r+1]+(x-lo)*z
        N=new
    d=m+s-1;G=np.zeros((d,d));M=np.zeros((d,d));c=np.zeros(d);I=np.arange(m)
    for p in range(s):
        np.add.at(c,I+p,(w*f*N[p]).sum(1))
        for r in range(s):
            np.add.at(G,(I+p,I+r),(w*N[p]*N[r]).sum(1));np.add.at(M,(I+p,I+r),(w*f*N[p]*N[r]).sum(1))
    e=1/np.sqrt(np.diag(G));G*=e[:,None]*e;M*=e[:,None]*e;c=c*e
    X=np.linalg.solve(G,np.c_[M,c]);P2=c@X[:,-1]
    return (1+a)**2/(1+2*a)-P2,np.trace(X[:,:-1])-P2
def run(s,a):
    ms=np.unique(np.round(1.12**np.arange(0,61)).astype(int));ms=ms[ms<=800]
    R=np.array([parts(s,a,np.linspace(0,1,m+1)) for m in ms])
    p=1+2*a if 1+2*a<2*s else 2*s         # bias ~ A m^-p + B m^-(p+1), noise trace ~ m + c m^max(-a,0) + d beyond m=800
    y=ms[-6:].astype(float);cb=np.linalg.lstsq(np.c_[y**-p,y**-(p+1)]/R[-6:,:1],np.ones(6),rcond=None)[0]
    cv=np.linalg.lstsq(np.c_[y**max(-a,0),y**0] if a<0 else np.c_[y**0],R[-6:,1]-y,rcond=None)[0]
    z=np.unique(np.round(800*1.03**np.arange(1,330)));Rz=np.c_[cb[0]*z**-p+cb[1]*z**-(p+1),z+(cv[0]*z**-a+cv[1] if a<0 else cv[0])]
    me=np.r_[ms,z];E=np.r_[R,Rz]
    mi=np.unique(np.round(1.1**np.arange(0,62)).astype(int));mi=mi[mi<=300];k0=(2*s+1)/(1+a)
    ks=[k0*g for g in(.4,.55,.7,.85,1,1.2)];Ir={(m,k):parts(s,a,(np.arange(m+1)/m)**k) for k in ks if k>1 for m in mi}
    key=list(Ir);V=np.array([Ir[k] for k in key]);out=[]
    for n in(1e3,1e4,1e5,1e6):
        le=E[:,0]+E[:,1]/n;li=V[:,0]+V[:,1]/n;i,j=le.argmin(),li.argmin();out.append((n,le[i],me[i],li[j],*key[j]))
    return out
if __name__=="__main__":
    a=float(sys.argv[1])
    for s in(1,2,3):
        o=run(s,a);g=-a
        reg=min(2*s/(2*s+1),(1+2*a)/(2+2*a));irr=min(2*s/(2*s+1),(1-2*g)/(1-g)) if a<0 else 2*s/(2*s+1)
        print(f"a={a} s={s} theory exponents equal {reg:.3f} free {irr:.3f}")
        for t,(n,le,m,li,mi,k) in enumerate(o):
            ex='' if t==0 else f" local exponents {-np.log10(le/o[t-1][1]):.3f} {-np.log10(li/o[t-1][3]):.3f}"
            print(f"  n={n:.0e} equal {le:.5f} m={m:.0f} | graded {li:.5f} m={mi} kappa={k:.1f} | ratio {le/li:.2f}{ex}")
