exec(open('/workspace/quadgap.py').read().split('if __name__')[0])
def data(n):
 N=2*n+1
 x=np.arange(-n-2,n+2,.001)+.0005
 # H(x-.5) test on w' for φ, ψ(u)=-sgn(u)(.5-|u|)+
 H=-np.sign(x+.5)*np.maximum(0,np.minimum(np.abs(x+.5),1-np.abs(x+.5)))**2/2
 v=np.array([Z(x-i-j,k) for j,k in [(0,0),(.5,0),(.5,1),(0,1)] for i in range(-n,n+1)]+[H])*sqrt(.001)
 return v@v.T
def make(K,a):
 N=len(a)
 K=K.copy()
 p=np.cumsum(np.eye(N)[N//2]-a)
 D=np.zeros_like(K); R=np.zeros_like(K)
 for i in range(N):
  D[i,i]=a[i];D[N+i,2*N+i]=D[2*N+i,N+i]=-p[i]
  R[i,3*N+i]=R[3*N+i,i]=a[i]
 Q=D@K
 return sqrt(np.trace(R@K@R@K)*2/12),Q,K
import scipy.optimize as so
from scipy.special import ndtr
def check(T,d,k,beta=1,verbose=False):
 v,Q,K=T
 t=d**1.5
 def p(x):
  c=min(x,.5)
  return 2*beta/(3*(1+x))-k/(1-k)*t*t*(3/16)*(c-4*c**3/3)**2/x
 D=t*t/6-4/3*beta+min(0,so.minimize_scalar(p,bounds=(.02,1),method='bounded').fun)
 f0=t*t/12+2/3*beta*(2-beta)+k*beta**2*(K[0,0]-v)-d*.83
 # upper via MGf
 def m(s):
  C=np.eye(len(Q))-2*s*k*beta**2*Q
  r=np.linalg.det(C)
  if r<0:return 100
  V=(K@np.linalg.inv(C))[-1,-1]*4*t*t*beta**2
  return exp(-D*s+V*s*s/2)/sqrt(r)/s/exp(1)
 R=so.minimize_scalar(m,bounds=(.1,min(4,.45/(np.linalg.eigvals(Q).real.max()*k*beta**2))),method='bounded')
 sig=sqrt(4*t*t*beta**2*K[-1,-1]+2*k*k*beta**4*np.trace(Q@Q))
 z=(D-k*beta**2*K[0,0])/sig
 approx=sig*(exp(-z*z/2)/sqrt(2*pi)-z*ndtr(-z))
 if verbose:print('D',round(D,4),'v',round(v,4),'f0',round(f0,5),'chern',round(R.fun,5),round(R.x,3),'approx',round(approx,5), 'f0-approx', round(f0-approx,5),'corr',((K@Q)[-1,-1]/K[-1,-1]).round(4))
 return f0,R.fun,approx
if __name__=='__main__':
 for n in [2,3,4,5,6,7,8]:
  K=data(n)
  a=np.ones(2*n+1)/(2*n+1)
  T=make(K,a)
  for k in [.37,.4,.445,.49]:
   check(T,2.61,k,.99,True)
