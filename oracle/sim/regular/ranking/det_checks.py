"""Deterministic checks. (a) raw lag sums T_l versus end-corrected S_l when f(0)>0. (b) closed forms for alpha_K, Sigma_K, the constant
multiplier in the optimality proof. (c) spline on histogram: deterministic part and mean of |Pi zeta_G|^2 over the window, in units gamma_n."""
import numpy as np
from scipy.linalg import solveh_banded
from fractions import Fraction as Fr
def dens(name):
    if name=="lin": return (lambda x:x+.8*(x*x-x)),2.56,1+2.56/12
    if name=="beta": return (lambda x:3*x**2-2*x**3),12.,1.2
    if name=="tent": return (lambda x:np.where(x<.5,2*x*x,1-2*(1-x)**2)),16.,4/3
print("(a) range over the window of [mean of BCV criterion - 12 M0]/12 in units gamma_n; raw T_l vs differences S_l")
for name in("lin","beta","tent"):
    F,A,f2=dens(name)
    for m0 in(100,1000,10000):
        n=6*m0**3/A;gam=np.sqrt(f2*m0*np.log(m0))/n;w=int(m0**.75);R=[];S=[]
        for m in np.unique(np.linspace(m0-w,m0+w,41).astype(int)):
            p=np.diff(F(np.arange(m+1)/m));pp=(p*p).sum()
            M0=m/n+A/(12*m*m)
            ET0=m*pp*(1-1/n)+m/n;ET1=m*(1-1/n)*(p[1:]*p[:-1]).sum()
            d=np.diff(p);vS=(2-p[0]-p[-1]-(d*d).sum())/n
            ES=m/2*((d*d).sum()+vS)
            R.append(2*ET0-2*ET1+10*m/n-12*M0);S.append(2*ES+10*m/n-12*M0)
        print(name,m0,"raw %.3f  differences %.4f"%(np.ptp(R)/12/gam,np.ptp(S)/12/gam))
print("(b)")
for K in range(1,9):
    Sg=sum((2*l+1)**2 for l in range(1,K+1));a={l:-Fr((K+1)**2-l*l,Sg) for l in range(1,K+1)};a[0]=-2*sum(a.values())
    al=-12*sum(l*l*a[l] for l in range(1,K+1))
    assert Sg+1==Fr((K+1)*(2*K+1)*(2*K+3),3) and al==Fr(2*K*(K+1)*(K+2)*(2*K+1)*(2*K+3),5*Sg) and a[0]-a[1]==1
    c=Fr(Sg,Sg+1);x=lambda l:(1 if l==0 else 0)-c*(a.get(abs(l),0))
    assert {(2*x(l)-x(l+1)-x(l-1))/6 for l in range(-K,K+1)}=={Fr(1,3*(Sg+1))}
print("closed forms and constant multiplier exact for K=1..8")
print("(c) spline: range over window of deterministic part minus |f_G-f|^2, and of mean of |Pi zeta_G|^2, units gamma_n")
def proj(m,nk,V):
    dl=1/nk;kn=np.arange(nk+1)/nk;ab=np.zeros((2,nk+1));ab[1]=2*dl/3;ab[1,[0,-1]]=dl/3;ab[0,1:]=dl/6
    G1=np.r_[0,np.cumsum(V)/m];G2=np.r_[0,np.cumsum(G1[:-1]/m+V/(2*m*m))]
    j=np.minimum((kn*m+1e-9).astype(int),m-1);u=kn-j/m;Y=G2[j]+G1[j]*u+V[j]*u*u/2
    b=np.empty(nk+1);b[1:-1]=(Y[2:]-2*Y[1:-1]+Y[:-2])/dl;b[0]=(Y[1]-Y[0])/dl;b[-1]=G1[-1]-(Y[-1]-Y[-2])/dl
    return b@solveh_banded(ab,b)
def meanq(m,nk,p):   # sum_i int (phi_i)_G^2 f = tr(Gram^{-1} B), B_ij = sum_bins p mean(hat_i)mean(hat_j)
    from scipy.interpolate import interp1d
    dl=1/nk;x=np.arange(m+1)/m
    H=np.zeros((nk+1,m))
    for i in range(nk+1):
        a=lambda y:np.where(y<-dl,0,np.where(y<0,(y+dl)**2/(2*dl),np.where(y<dl,dl-(dl-y)**2/(2*dl),dl)))
        H[i]=m*np.diff(a(x-i*dl))
    Gm=np.diag(np.r_[dl/3,np.full(nk-1,2*dl/3),dl/3])+np.diag(np.full(nk,dl/6),1)+np.diag(np.full(nk,dl/6),-1)
    return np.trace(np.linalg.solve(Gm,(H*p)@H.T))
for name in("lin","beta","tent"):
    F,A,f2=dens(name)
    for m0 in(100,400,1600):
        n=6*m0**3/A;gam=np.sqrt(f2*m0*np.log(m0))/n;w=int(m0**.75);nk=int(np.ceil(n**.25));a=[];b=[]
        for m in np.unique(np.linspace(m0-w,m0+w,25).astype(int)):
            p=np.diff(F(np.arange(m+1)/m));a.append(m*(p*p).sum()-proj(m,nk,p*m)-(f2-m*(p*p).sum()));b.append(meanq(m,nk,p)/n)
        print(name,m0,"knots",nk,"%.3f  %.4f"%(np.ptp(a)/gam,np.ptp(b)/gam))
