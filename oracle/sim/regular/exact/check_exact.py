import numpy as np
from scipy.linalg import solve_banded
def G(U,m):  # bin averages of cumulative
    return U
def setup(fun,F,K):
    # exact-ish L2 projection on linear splines via fine Gauss quadrature on knot cells
    q=200000//K; x=(np.arange(K*q)+.5)/(K*q); t=(x*K)%1; c=(x*K).astype(int); w=1/(K*q); fx=fun(x)
    b=np.bincount(c,fx*(1-t)*w,K+1)+np.bincount(c+1,fx*t*w,K+1)
    ab=np.zeros((3,K+1)); ab[1]=2/(3*K); ab[1,[0,-1]]=1/(3*K); ab[0,1:]=ab[2,:-1]=1/(6*K)
    return solve_banded((1,1),ab,b)
gl,gw=np.polynomial.legendre.leggauss(6)
def E(U,V,m,s=40): # <U-U_m,V-V_m>
    e=np.arange(m*s)/(m*s); X=e[:,None]+(gl+1)/2/(m*s); W=gw/2/(m*s)
    u=U(X);v=V(X); bu=(u*W).sum(1).reshape(m,s).sum(1)*m; bv=(v*W).sum(1).reshape(m,s).sum(1)*m
    return (u*v*W).sum()-(bu*bv).sum()/m
# 1. deterministic error a(m), tent and wave density
c0=.37
tent=lambda x:np.where(x<c0,2*x/c0,2*(1-x)/(1-c0))
for m0 in (100,300,1000):
    n=6*m0**3/(4/c0+4/(1-c0)); K=int(np.ceil(n**.25)); g=setup(tent,None,K)
    sp=lambda x:np.interp(x,np.arange(K+1)/K,g)
    e0=lambda x:sp(x)-tent(x)
    ms=np.arange(m0-60,m0+61,3); a=np.array([E(tent,e0,m) for m in ms]); a-=np.median(a)
    gap=np.sqrt(2*4/3*m0)/n/np.sqrt(np.log(n))
    print('tent',m0,'2|a-med| / (sqrtV/sqrtlog n): median %.4f  90%% %.4f max %.4f'%tuple(np.quantile(2*abs(a)/gap,[.5,.9,1])))
for N in (100,300,1000):
    be=.3; gam=N**-be; f=lambda x:1+(x-.5)+gam*np.sin(2*np.pi*N*x)/(2*np.pi*N)
    n=6*N**3; K=int(np.ceil(n**.25)); g=setup(f,None,K); sp=lambda x:np.interp(x,np.arange(K+1)/K,g)
    r=lambda x:f(x)-sp(x); ms=np.array([N-3,N-2,N-1,N,N+1,N+2,N+3])
    M=np.array([m/n+E(f,f,m) for m in ms]); Q=np.array([m/n+E(f,f,m)+2*E(f,lambda x:-r(x),m) for m in ms])
    gm=np.sqrt(13/12*N*np.log(N))/n
    print('wave',N,'risk/gamma',np.round((M-np.median(M))/gm,3),'criterion',np.round((Q-np.median(Q))/gm,3))
# 2. inf_k int f^2 ||kx||
x=(np.arange(400000)+.5)/400000
for nm,f in (('beta',6*x*(1-x)),('tent',tent(x))):
    v=[np.mean(f**2*abs((k*x+.5)%1-.5)) for k in range(1,60)]; print(nm,'c*/|f|^2',min(v)/np.mean(f**2),'limit .25')
