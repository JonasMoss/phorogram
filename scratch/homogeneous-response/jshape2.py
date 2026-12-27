from midnoise_opt import *
from scipy.special import ndtr
def penalty(c,s,r):
 a,b=(-r-c)/s,(r-c)/s
 da=np.exp(-a*a/2)/(2*np.pi)**.5
 db=np.exp(-b*b/2)/(2*np.pi)**.5
 return (r*r-c*c-s*s)*(ndtr(b)-ndtr(a))-2*c*s*(da-db)-s*s*(a*da-b*db)
def QQ(d,z,l,t):
    l,t=np.broadcast_arrays(l,t)
    k,x=np.minimum(l,t),np.maximum(l,t)
    h=np.maximum(0,d+k-x)
    c=1/x-k/(3*x**2)
    a=(k*d*d/6-d**3/30-h**5/(60*d*d))/(k*x)**2
    b=(k*d*d-d**3/3-h**3/6)/(3*(k*x)**2)
    u=(k*d*d/3-d**3/12-h**4/(24*d))/(k*x)**2
    return c-a*(1-z)**2-2*z*(1-z)*u-z*z*1.5*b,b
def calc(x,d,ls):
  l,ratio,k,weight,A,t,r,c,z,o=x
  u=o*d
  l0=np.array([d,l])
  w=np.array([ratio,1-ratio])
  L0=(1+z-z*z/2)
  T=d*d/12*(1+2*z)
  q=(1-weight)*d/6*L0
  qa,qb=QQ(d,z,l0[:,None],ls)
  ca,cb=QQ(d,z,l0[:,None],l0)
  qb=Q(u,l0[:,None],ls)[1]
  cb=Q(u,l0[:,None],l0)[1]
  cost=2*w@qa-w@ca@w
  S=w@cb@w
  sd=(k*k*S*6)**.5
  jcost=weight*L0*d/u*(2*k*w@qb-k*k*S+((r*r*(1-u/ls)-penalty(c,sd,r))-(u-c)**2-(d-u)*u)/6.)
  V=ls**2/12
  M=(2*A-A*A/ls)+np.maximum(0,ls+d-2*A)**2/(2*(1+1/(t*d))*ls)+t*V
  return ((cost+jcost+L0*d*d/6-T+q*(M-d))/(1+q*t))
def opt2(d,truncate=True):
 ls=np.linspace(d,2*d,401)
 if not truncate:ls=np.r_[ls,np.linspace(2*d,10,200),np.linspace(10,80,80)]
 x=[1.7*d,.8,1,.4,d+.3,.2,.8,1.65,.0,.83,.55]
 def v(x):return calc(x[:-1],d,ls)-x[-1]
 r=minimize(lambda x:-x[-1],x,constraints=[dict(type='ineq',fun=v)],method='SLSQP',options={'ftol':1e-12},bounds=[(d,8),(.0,1),(.01,3),(.0,1),(d,4),(.00001,2),(0,4),(0,4),(-.7,2),(.03,1),(.35,1.05)])
 print(d,-r.fun,np.round(r.x,4),ls[np.argsort(v(r.x))[:4]],flush=True)
if __name__=='__main__':
 for f in (False,True):
  for d in (1.5,1.585,1.9,2.543):opt2(d,f)
