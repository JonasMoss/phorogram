from midnoise_opt import *
def calc(x,d,ls):
  l,ratio,k,weight,v,A,t=x
  l0=np.array([d,l])
  w=np.array([ratio,1-ratio])
  q=(1-weight)*d/6
  def kernel(l1,l2):
    a,b=Q(d,l1,l2)
    return a+weight*b
  cost=2*w@kernel(l0[:,None],ls)-w@kernel(l0[:,None],l0)@w
  V=ls**2/12
  M=(2*A-A*A/ls)+np.maximum(0,ls+d-2*A)**2/(2*(1+1/(t*d))*ls)+t*V
  return ((cost+d*d/12+q*(M-d))/(1+q*t))*(1-v)+v*V
def run(d):
 ls=np.r_[np.linspace(d,8,1000),np.linspace(8,80,80)]
 x=[4.6,.8,1,.4,.03,2,.3]
 r=minimize(lambda x:-min(calc(x,d,ls)),x,method='Nelder-Mead',options={'maxiter':3000},bounds=[(d,8),(.0,1),(1,1),(.0,1),(.0,.2),(d,4),(.00001,2)])
 print(d,-r.fun,np.round(r.x,4),ls[np.argsort(calc(r.x,d,ls))[:4]])
for d in (1.5,1.55,1.6,1.63,1.65,1.7,1.9):run(d)
