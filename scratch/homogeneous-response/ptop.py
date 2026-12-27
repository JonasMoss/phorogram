import numpy as np
from scipy.special import ndtr
from scipy.optimize import minimize
d=2.535;t=d**1.5
u=(np.arange(96)+.5)/96
x0=np.pi*u/2
def p(x): return np.cos(x)/np.sinc(x/np.pi)
from numpy.polynomial.hermite import hermgauss
w,j=hermgauss(32)
w*=2**.5;j/=np.pi**.5
Y=w[:,None,None];Z=w[None,:,None];X=w[None,None,:];jw=j[:,None,None]*j[None,:,None]*j[None,None,:]
def fun(q,test=False):
 r=q[0]
 x=x0*r
 b=np.sinc(x/np.pi)
 a=np.interp(u,np.linspace(0,1,len(q)-1),q[1:])
 m=a*a*b*b*r/len(a)
 H=((2*a-a*a)*b*b).mean()*r
 T=(a*b*b).mean()*r
 k=2*(a*b*b*(2*p(x)-1)).mean()*r
 c=.55*np.pi*r*r*(a*u).mean()
 F=(4*a*a*np.sin(x)**2).mean()*r
 h=(x/np.sin(x)**2-1/np.tan(x))/2
 U=(m*h*h).sum()
 xx=x[:,None]
 K=(p(xx-x)-p(xx+x))/2
 D=(K@(h*m))@(h*m)/U
 sig=((m*(K@(h*m)-D*h)**2).sum()/U)**.5
 B=p(x)*p(xx)-(p(xx+x)+p(xx-x))/2
 J=m@np.diag(B)
 M=(m@(B*B)@m)**.5
 row=2*T-k-t*t/6-2*t*np.sqrt(U)*Y-D*Y*Y+2*sig*Y*Z+(J-M)*X*X
 z=np.sqrt(np.maximum(-row/M,0))
 C1=(2*jw*((M+row)*ndtr(-z)+M*z*np.exp(-z*z/2)/np.sqrt(2*np.pi))).sum()
 r2=(t-2*np.sqrt(c))/np.sqrt(F)
 C2=k*np.sqrt(F)/(2*np.sqrt(c))*(np.exp(-r2**2/2)/np.sqrt(2*np.pi)-r2*ndtr(-r2))
 R=(t*t/12+H-C1-C2)/d
 if test: print(q.round(4),H,T,k,c,F,U,D,sig,J,M,C1,C2,R)
 return -R
q=np.r_[.99,.97-.64*np.linspace(0,1,13)**4]
fun(q,True)
opt=minimize(fun,q,bounds=[(.95,.999)]+[(0,1)]*13,method='L-BFGS-B',options={'ftol':1e-9})
fun(opt.x,True)
