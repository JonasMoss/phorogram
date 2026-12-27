from jshape3 import *
from scipy.special import ndtr
def calc(x,d,ls):
 t=d**1.5
 p,c,r,eta,zet,mu,rho,q,wg,ez,j,ell=x
 u0=u*rho
 b2=np.sinc(u0*.5)**2
 D=(2*np.sin(np.pi*u0*.5))**2
 bb=np.sinc(j/2); rr=(np.sinc(u0/2)*bb*(1/np.sinc((u0+j)/2)+1/np.sinc((u0-j)/2))/2-1)/np.sqrt(bb*bb*(1+1/np.sinc(j))/2-1)
 a=(eta*b2+(1-eta)*np.sinc(u0*1.6*.5)**2)/(b2*(1+zet*(1/np.sinc(u0)-1))+mu*(1-ez*rr)**2)
 v0=np.array([p,1-p])
 L=np.array([1,ell])
 qa,qb=Q(1,L[:,None],ls)
 ca,cb=Q(1,L[:,None],L)
 B=2*v0@qa-v0@ca@v0
 G=2*rho*np.mean(D[:,None]*a[:,None]*np.sinc(u0[:,None]*ls[None,:]*.5)**2,axis=0)
 vv=rho*np.mean(D*b2*a*a)
 v=rho*np.mean(.5*D*b2*a*a*(1/np.sinc(u0)-1))
 s=np.sqrt(rho*np.mean(D*a*a))
 aa=u0*np.pi/2
 s=np.sqrt(rho*np.mean(D*a*a*(1-ez*rr)**2)/(1+ez**2))
 C=penalty(c/np.sqrt(1+ez**2),s,np.sqrt(r*r+v*z*z))@w
 sd=np.sqrt(6*v0@cb@v0)
 h=ls-1
 a=np.minimum(q,4*wg/np.maximum(1e-20,h*h))
 z0=(q-t)/sd
 cap=2*np.sqrt(wg/q)
 extra=q*q*h**3/(12*ls*(1+wg*h*h/5))-sd**2*((1+z0*z0)*ndtr(z0)+z0*np.exp(-z0*z0/2)/(2*np.pi)**.5)/(2*wg)
 return (t*t/12+B+extra+(G-vv-(t-c)**2+r*r*(1-1/ls)-C)/6)/d
def opt(d):
 t=d**1.5
 ls=np.r_[np.linspace(1,3,81),np.linspace(3,20,55)]
 x=np.array([.85,t+.15,t-.75,.95,.03,.05,.999,t-.95,.8,.22,.78,1.6,.68])
 def v(x):return np.r_[calc(x[:-1],d,ls)-x[-1]]
 r=minimize(lambda x:-x[-1],x,constraints=[dict(type='ineq',fun=v)],method='SLSQP',options={'ftol':1e-12},bounds=[(.0,1),(0,t+2),(0,t+1),(.05,2),(.0001,.5),(.001,.5),(.997,.9999),(0,t+1),(.05,20),(0,1),(.1,.99),(1,3),(.25,1.05)])
 print(d,-r.fun,np.round(r.x,5),np.min(calc(r.x[:-1],d,np.linspace(1,7,1100))),flush=True)
if __name__=='__main__':
 for d in (2.543,2.539,1.9): opt(d)
