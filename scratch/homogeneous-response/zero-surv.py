exec(open('/workspace/zero-est.py').read().split('for d in')[0])
from scipy.special import gammaln
def survival(T=.5,K=5,N=20):
 def moment(c):
  k=np.arange(4*N+4)
  y=c**(-(k+1)/2)*np.exp(gammaln((k+1)/2))/2
  vals=y.copy()
  for i in range(1,24):
    y=c**(-(k+i+1)/2)*np.exp(gammaln((k+i+1)/2))/2
    vals+=y*(-T)**i*np.exp(-gammaln(i+1))
  return vals
 m=np.arange(1,2*N,2)
 z=moment(3/(2*T))[m+1]*4/T/np.sqrt(np.pi*T)
 mat=2*np.exp(-gammaln(m+1)-m*np.log(T))/np.sqrt(2*np.pi*T)
 mats=[]
 for i in range(2,K+1):
    mats.append(((z*mat)@moment(1/(2*T))[m[:,None]+m[None,:]])*2*np.exp(-gammaln(m+1)))
    z=(z*mat)@moment(1/T)[m[:,None]+m[None,:]]
 def calc(x):
  res=[2*x,np.zeros_like(x)]
  for i,q in enumerate(mats,2):
    t=T*x*x/2+sum(T*(x+r*T)**2 for r in range(1,i))
    res.append(np.exp(-t/2)*(np.maximum(0,x[...,None]+i*T)**m@q))
  return np.max(res,axis=0)
 return calc
a=np.arange(-1.8,2.1,.2)
for N in [20,40,60]:
 for T in [.75,.5,.35,.25]:
  print(N,T,np.round(survival(T,int(4/T),N)(a),4))
