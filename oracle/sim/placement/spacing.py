"""Concavity of F(g) = E max_{0<=k<=m} W(g_1+...+g_k) in the gaps, m up to 200 (numpy only).
Exact formulas, one-dimensional quadrature. See oracle/notes/equal-spacing.md, section 5.
Hessian in the times: for i<j, with a,d the (depth/gap) on the outer side of i and j and b,c the
same on the inner side, all on the event that both points are the maximum,
  d2F/dt_i dt_j = (1/4) density(X_i=X_j=max) E[(b-a)(c-d)]   (plus 1/g on one step if j=i+1),
and the rows sum to zero.  python3 spacing.py > spacing.txt"""
import numpy as np, sys, time
np.seterr(all="ignore")
S2=np.sqrt(2*np.pi); Q=14
GX,GW=np.polynomial.legendre.leggauss(Q)
BW=np.array([1/np.prod(GX[i]-np.delete(GX,i)) for i in range(Q)])
def interp(z):
    d=z[:,None]-GX; hit=np.abs(d)<1e-14
    M=BW/np.where(hit,1,d); M/=M.sum(1,keepdims=True); r=hit.any(1); M[r]=hit[r]; return M
def nodes(e):
    h=(e[1:]-e[:-1])/2; return (((e[1:]+e[:-1])/2)[:,None]+h[:,None]*GX).ravel(),(h[:,None]*GW).ravel()
class Grid:
    """Functions on (0,L), polynomials of degree Q-1 on geometric panels that start at sqrt(least gap)."""
    def __init__(s,gmin,T,L=None,ratio=1.6):
        a=np.sqrt(gmin); L=L or 9.5*np.sqrt(T); b=[0,a]
        while b[-1]<L: b.append(b[-1]*ratio)
        b[-1]=L; s.b=np.array(b); s.L=L; s.h=np.diff(s.b)/2; s.c=(s.b[1:]+s.b[:-1])/2
        s.x,s.w=nodes(s.b); s.N=len(s.x); s.cache={}
    def K(s,g):   # f -> int_0^L phi_g(x-y) f(y) dy, exact for piecewise polynomials up to quadrature
        if g in s.cache: return s.cache[g]
        sd=np.sqrt(g); A=np.zeros((s.N,s.N))
        for p in range(len(s.h)):
            lo,hi=s.b[p],s.b[p+1]; col=slice(p*Q,(p+1)*Q); n=int(np.ceil((hi-lo)/sd))
            if n<=400:
                y,w=nodes(np.linspace(lo,hi,n+1))
                A[:,col]=(np.exp(-(s.x[:,None]-y)**2/(2*g))/(S2*sd)*w)@interp((y-s.c[p])/s.h[p])
            else:
                for i in np.where((s.x>lo-9*sd)&(s.x<hi+9*sd))[0]:
                    y,w=nodes(np.linspace(max(lo,s.x[i]-9*sd),min(hi,s.x[i]+9*sd),19))
                    A[i,col]=(np.exp(-(s.x[i]-y)**2/(2*g))/(S2*sd)*w)@interp((y-s.c[p])/s.h[p])
        s.cache[g]=A; return A
def phi(x,g): return np.exp(-x*x/(2*g))/np.sqrt(2*np.pi*g)
def hess(g,G=None,ratio=1.6):
    """F and its Hessian in the times t_0..t_m."""
    g=np.asarray(g,float); m=len(g); G=G or Grid(g.min(),g.sum(),ratio=ratio); x,w=G.x,G.w
    r0=np.ones(m+1); r1=np.zeros(m+1); l0=np.ones(m+1); l1=np.zeros(m+1); f=np.ones(G.N)
    for i in range(m-1,-1,-1): v=w*phi(x,g[i])*f; r0[i]=v.sum(); r1[i]=v@x/g[i]; f=G.K(g[i])@f
    f=np.ones(G.N)
    for i in range(1,m+1): v=w*phi(x,g[i-1])*f; l0[i]=v.sum(); l1[i]=v@x/g[i-1]; f=G.K(g[i-1])@f
    H=np.zeros((m+1,m+1)); F=0
    E=[np.array([phi(x,v),phi(x,v)*x/v]) for v in g]; t=np.r_[0,np.cumsum(g)]
    f=np.zeros((G.N,2*m))                      # columns: all starting points i<j at once
    for j in range(1,m+1):
        i=j-1; k=phi(0,g[i])
        F+=g[i]*l0[i]*k*r0[j]; H[i,j]=.25*k*(l0[i]*r0[j]/g[i]+l1[i]*r1[j])
        if i>0:
            M=(E[j-1]*w)@f[:,:2*i]; I=np.arange(i); M=M.reshape(2,i,2)   # M[c,i,b]
            F+=((t[j]-t[I])*l0[I]*M[0,:,0]*r0[j]).sum()
            H[I,j]=.25*(M[1,:,1]*l0[I]*r0[j]-M[1,:,0]*l1[I]*r0[j]-M[0,:,1]*l0[I]*r1[j]+M[0,:,0]*l1[I]*r1[j])
        if j<m:
            if i>0: f[:,:2*i]=G.K(g[j-1])@f[:,:2*i]
            f[:,2*i:2*i+2]=E[j-1].T
    H=H+H.T; np.fill_diagonal(H,-H.sum(1)); return F,H
def Hgap(H): m=len(H)-1; L=np.tril(np.ones((m+1,m)),-1); return L.T@H@L
def lam(H):
    """Least eigenvalue of D^(-1/2)(-Hess F)D^(-1/2), D the diagonal of -Hess F, gaps as variables. (A) iff >=0."""
    A=-Hgap(H); d=np.sqrt(np.diag(A)); return np.linalg.eigvalsh(A/np.outer(d,d))[0]
def F_only(g,G):
    """E Z_m by the backward recursion for Z_k=(Z_{k-1}+N)^+."""
    from math import erf
    P=lambda z,s: .5*(1+np.array([erf(v/s/np.sqrt(2)) for v in np.atleast_1d(z)]))
    v=G.x.copy(); v0=0.
    for k in g[::-1]: v,v0=G.K(k)@v+v0*P(-G.x,np.sqrt(k)),(G.w*phi(G.x,k))@v+v0/2
    return v0
if __name__=="__main__":
    t0=time.time(); rng=np.random.default_rng(1)
    print("1. Precision. Spitzer value minus F at equal gaps, and least eigenvalue on two grids")
    for m in (2,10,40): print("  m",m,"error %.1e"%(hess(np.ones(m))[0]-(1/np.sqrt(np.arange(1,m+1))).sum()/S2))
    g=np.array([1,.3,2,.01,5,.4]); G=Grid(.009,9); I=np.eye(6); h=1e-3; f=lambda v: F_only(v,G)
    H=Hgap(hess(g)[1]); print("  F, two methods, difference %.1e"%(hess(g)[0]-f(g)))
    print("  Hessian against second differences (step 1e-3), largest difference %.1e, largest entry with gap 0.01 left out %.2f"%(
      max(abs((f(g+h*I[i]+h*I[j])-f(g+h*I[i]-h*I[j])-f(g-h*I[i]+h*I[j])+f(g-h*I[i]-h*I[j]))/4/h/h-H[i,j]) for i in range(6) for j in range(6) if 3 not in (i,j)),
      max(abs(H[i,j]) for i in range(6) for j in range(6) if 3 not in (i,j))))
    print("2. Least normalised eigenvalue of -Hessian, structured gaps (second number: change on a finer grid)")
    def show(name,g):
        a=lam(hess(g)[1]); b=lam(hess(g,ratio=1.35)[1]); print("  m %3d %-34s %.6f  %.0e"%(len(g),name,a,abs(a-b)),flush=True)
    m=20; k=np.arange(m)
    for name,g in [("equal",k*0+1.),("alternating 1, 0.01",np.where(k%2,.01,1)),("alternating 1, 0.0001",np.where(k%2,1e-4,1)),
        ("one tiny gap in the middle",np.where(k==10,1e-4,1)),("one large gap in the middle",np.where(k==10,1e4,1)),("geometric, ratio 2",2.**k),
        ("geometric, ratio 1.3",1.3**k),("clusters of 5, 1 and 0.01",np.where(k%5==4,1,.01)),
        ("small in the middle",2.**np.abs(k-10)),("large in the middle",2.**-np.abs(k-10))]: show(name,g)
    b=np.array([-1.49,-5.1,.75,-3.21,-1.5,-3.43,2.33,-.19,-.22,-.15,-.02,.12,.25,.39,.47,.74,.87,.93,1.1,1.3,1.38,1.11,2.67,.9])
    show("worst of a 4 min search (stored)",np.exp(b))
    for m in (50,100,200): show("equal",np.ones(m))
    for p in (.5,1,2): show("g_k = k^%g"%p,np.arange(1,101)**p)
    print("3. Random search with descent, 8 s for each m: least value found")
    for m in (3,6,12):
        best=9; s=1.; t1=time.time()
        while time.time()-t1<8:
            l=(rng.normal(size=m)*rng.choice([.3,1,3]) if time.time()-t1<3 else bl+s*rng.normal(size=m)); l=np.clip(l-l.mean(),-6,6)
            v=lam(hess(np.exp(l))[1])
            if v<best: best,bl=v,l
            elif time.time()-t1>3: s=max(.995*s,.02)
        print("  m",m,"%.4f"%best,"log gaps",np.round(bl,2))
    print("4. (B) directly: mean over cyclic shifts minus the value at equal gaps, largest of random patterns of mean gap 1")
    for m in (5,10,20):
        w=-9; e=(1/np.sqrt(np.arange(1,m+1))).sum()/S2
        for r in range(8):
            g=np.exp(rng.normal(size=m)*[.03,.3,1,2][r%4]); g/=g.mean(); G=Grid(g.min(),m)
            w=max(w,np.mean([F_only(np.roll(g,j),G) for j in range(m)])-e)
        print("  m",m,"%.2e"%w)
    print("seconds %.0f"%(time.time()-t0),file=sys.stderr)
