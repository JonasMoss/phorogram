import numpy as np

def solveh_banded(ab,b):
    o,d=ab[0].tolist(),ab[1].tolist();b=b.tolist();n=len(d)
    for i in range(1,n):
        m=o[i]/d[i-1];d[i]-=m*o[i];b[i]-=m*b[i-1]
    x=[0.]*n;x[-1]=b[-1]/d[-1]
    for i in range(n-2,-1,-1): x[i]=(b[i]-o[i+1]*x[i+1])/d[i]
    return np.array(x)
C=.2192;N=2**20;x=(np.arange(N)+.5)/N;x0=.4
def f(a):
    g=(x<x0)*1. if a==0 else 1-np.abs((x-x0)/.6)**a
    g=.5+g; return g/g.mean()
def bias(y,J):
    h=1/J;k=np.minimum((x*J).astype(int),J-1);t=x*J-k
    b=np.bincount(k,y*(1-t),J+1)/N+np.bincount(k+1,y*t,J+1)/N
    d=np.full(J+1,2*h/3);d[[0,-1]]=h/3;o=np.full(J+1,h/6);o[0]=0
    c=solveh_banded(np.array([o,d]),b); return ((y-(c[k]*(1-t)+c[k+1]*t))**2).mean()
Js=[2**j for j in range(0,16)]
print('best spline risk / limiting oracle risk; n = 1e3 1e4 1e5 1e6 1e8 1e10; exponent predicted')
for a in ('normal',1,.75,.6,.5,.4,.25,0):
    if a=='normal': y=np.exp(-((x-.5)/.18)**2/2);y=y/y.mean()
    else: y=f(a)
    if a in ('normal',): g=np.gradient(y,1/N)
    elif a==0: g=np.zeros(N)
    else: g=np.gradient(y,1/N)
    I=((y*abs(g))**(2/3)).mean(); B=[bias(y,J) for J in Js]
    R=[min(b+(J+1)/n for b,J in zip(B,Js))/(C*I*n**(-2/3)) if I>0 else min(b+(J+1)/n for b,J in zip(B,Js))*n**(2/3) for n in (1e3,1e4,1e5,1e6,1e8,1e10)]
    e=-2/15 if a=='normal' else (1-2*a)/(6*(a+1))
    print(a,'I=%.3f'%I,' '.join('%.2f'%r for r in R),'exp %.3f'%e)
