"""1. trace term of the plain rule: a narrow piece of f at 1/2 (width h/16), parity of m, knots at Z/K.
2. inf of int_I f^2 ||tx-b|| / min(1,|t|+||b||).  3. |f'|_far <= C P_far^(1/4) for the pieces of Proposition 5."""
import numpy as np
r=np.sqrt(3)-2; c1=np.sqrt(3)*(1-r)
def k(x,y,d):
    a=np.floor(x/d); b=np.floor(y/d); s=x/d-a; t=y/d-b; z=0
    for i,wi in((0,1-s),(1,s)):
        for j,wj in((0,1-t),(1,t)): z=z+wi*wj*np.sqrt(3)*r**np.abs(a+i-b-j)
    return z/d
for K,mm in((100,(2000,2001)),(1000,(40000,40001))):
    d=1/K
    for m in mm:
        h=1/m; x=.5+h/16*(np.arange(400)+.5-200)/400; w=np.maximum(0,1-abs(x-.5)*32*m); w/=w.sum()
        b0=np.floor(x*m)/m; y=b0[:,None]+h*(np.arange(4000)+.5)/4000
        T=(w*(k(x,x,d)-k(x[:,None],y,d).mean(1))).sum()
        print("K",K,"m",m,"trace term * d^2/h = %.3f, limit c1*%s = %.3f"%(T*d*d/h,'1/2' if m%2==0 else '1/4',c1/(2 if m%2==0 else 4)))
nm=lambda z:abs((z+.5)%1-.5)
for name,f,I in(("normal",lambda x:np.exp(-x*x/2)/np.sqrt(2*np.pi),(-2,2)),("exp",lambda x:np.exp(-x),(0,2))):
    x=np.linspace(*I,20001); f2=f(x)**2*(x[1]-x[0]); best=9
    for t in np.r_[0,np.geomspace(1e-3,60,1500)]:
        for b in np.r_[0,np.geomspace(1e-3,.5,25),1-np.geomspace(1e-3,.5,25)]:
            s=t+nm(b)
            if s>0: best=min(best,(f2*nm(t*x-b)).sum()/min(1,s))
    print(name,"min ratio %.4f, |f|^2_I/4 = %.4f"%(best,f2.sum()/4))
