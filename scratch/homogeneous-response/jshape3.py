from jshape import *
from scipy.special import roots_hermitenorm
z,w=roots_hermitenorm(60)
w=w/np.sqrt(2*np.pi)
u=(np.arange(300)+.5)/300
def calc(x,d,ls):
 t=d**1.5
 p,c,r,eta,zet,mu,rho=x
 u0=u*rho
 b2=np.sinc(u0*.5)**2
 D=(2*np.sin(np.pi*u0*.5))**2
 a=eta-zet*u**2-mu*u**6
 q,w0=Q(1,np.array([1,2])[:,None],ls)
 B=2*np.array([p,1-p])@q-np.array([p,1-p])@Q(1,np.array([1,2])[:,None],np.array([1,2]))[0]@np.array([p,1-p])
 G=2*rho*np.mean(D[:,None]*a[:,None]*np.sinc(u0[:,None]*ls[None,:]*.5)**2,axis=0)
 vv=rho*np.mean(D*b2*a*a)
 v=rho*np.mean(.5*D*b2*a*a*(1/np.sinc(u0)-1))
 s=np.sqrt(rho*np.mean(D*a*a))
 C=penalty(c,s,np.sqrt(r*r+v*z*z))@w
 return (t*t/12+B+(G-vv-(t-c)**2+r*r*(1-1/ls)-C)/6)/d
def opt(d):
 t=d**1.5
 ls=np.linspace(1,2,21)
 x=np.array([.85,t+.15,t-.75,.95,.1,.5,.98,.68])
 def v(x):return np.r_[calc(x[:-1],d,ls)-x[-1],x[3]-x[4]-x[5]]
 r=minimize(lambda x:-x[-1],x,constraints=[dict(type='ineq',fun=v)],method='SLSQP',options={'ftol':1e-12},bounds=[(.0,1),(0,t+2),(0,t+1),(.05,2),(-1,2),(-1,2),(.6,.999),(.25,1.05)])
 print(d,-r.fun,np.round(r.x,5),np.min(calc(r.x[:-1],d,np.linspace(1,2,300))),flush=True)
if __name__=='__main__':
 for d in (2.543,2.5,2.4,1.9,1.5): opt(d)
