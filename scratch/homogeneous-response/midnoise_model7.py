from midnoise_opt import *
from scipy.special import ndtr
def penalty(c,s,r):
 a,b=(-r-c)/s,(r-c)/s
 da=np.exp(-a*a/2)/(2*np.pi)**.5
 db=np.exp(-b*b/2)/(2*np.pi)**.5
 return (r*r-c*c-s*s)*(ndtr(b)-ndtr(a))-2*c*s*(da-db)-s*s*(a*da-b*db)
def calc(x,d,ls):
  l,ratio,k,weight,A,t,r,c=x
  l0=np.array([d,l])
  w=np.array([ratio,1-ratio])
  q=(1-weight)*d/6
  qa,qb=Q(d,l0[:,None],ls)
  ca,cb=Q(d,l0[:,None],l0)
  cost=2*w@qa-w@ca@w
  S=w@cb@w
  sd=(k*k*S*6)**.5
  jcost=weight*(2*k*w@qb-k*k*S+((r*r*(1-d/ls)-penalty(c,sd,r))-(d-c)**2)/6.)
  V=ls**2/12
  M=(2*A-A*A/ls)+np.maximum(0,ls+d-2*A)**2/(2*(1+1/(t*d))*ls)+t*V
  h=1+(r-c)/(k*d)
  gap=ls-d
  z=np.maximum(0,np.minimum(h,4*weight*r*k*d/3/np.maximum(1e-12,gap**2)))
  cost+=z*(2*h-z)*gap**3/(12*ls)
  return ((cost+jcost+d*d/12+q*(M-d))/(1+q*t))
def opt2(d):
 ls=np.r_[np.linspace(d,8,420),np.linspace(8,20,160),np.linspace(20,80,35)]
 x=[3.9,.8,1,.4,1.9,.2,.8,1.65,.55]
 def v(x):return calc(x[:-1],d,ls)-x[-1]
 r=minimize(lambda x:-x[-1],x,constraints=[dict(type='ineq',fun=v)],method='SLSQP',options={'ftol':1e-12},bounds=[(d,8),(.0,1),(.01,1),(.0,1),(d,4),(.00001,2),(0,4),(0,4),(.35,.95)])
 print(d,-r.fun,np.round(r.x,7).tolist(),flush=True)
for d in (1.5,1.505,1.51,1.515,1.52,1.55,1.585,1.60,1.7,1.8,1.9,2.,2.1,2.2,2.3,2.4,2.5):opt2(d)
