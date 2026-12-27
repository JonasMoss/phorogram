exec(open('/workspace/symq.py').read().split('for n in [4,6')[0])
def test(T,d,k,beta,s,verbose=True):
 v,Q,K=T
 t=d**1.5
 def p(x):
  c=min(x,.5)
  return 2*beta/(3*(1+x))-k/(1-k)*t*t*(3/16)*(c-4*c**3/3)**2/x
 D=t*t/6-4/3*beta+min(0,so.minimize_scalar(p,bounds=(.02,1),method='bounded').fun)
 f0=t*t/12+2/3*beta*(2-beta)+k*beta**2*(K[0,0]-v)-d*.83
 Q1=k*beta**2*Q;C=np.eye(len(Q))-2*s*Q1
 r=np.linalg.det(C)
 if r<0:return 100
 ci=np.linalg.inv(C)
 V=4*t*t*beta**2*K@ci
 W=(ci@ci@V.T@ci.T) if False else V@ci@ci
 v0=V[-1,-1]; z1=(V@Q1@ci)[-1,-1]; z2=(W@Q1@Q1)[-1,-1]; 
 U=np.arange(0,pi/2,0.001)
 omega=s*np.tan(U)
 rat= np.exp(-.5*omega**2*v0/(1+4*omega**2*z2/v0)).mean()*exp(1)/2
 pen=exp(-s*D+s*s*v0/2)/sqrt(r)/exp(1)/s
 if verbose:print('v', round(v,6),'D',round(D,6),'V', round(v0,6),'z1',round(z1,6),'z2',round(z2,6),'det',round(r,5),'rat',round(rat,5),'f0',round(f0,6),'pen',round(pen,6),'gain',round(f0-pen*rat,6))
 return f0-pen*rat
if __name__=='__main__':
 for n in [7,8,10,12,13,14,16,18,22]:
  K=symdata(n)
  a=np.ones(2*n)/(2*n)
  a= np.exp(-abs(np.arange(-n,n)+.5)*.07);a/=a.sum()
  T=symmake(K,a)
  test(T,2.61,.40,.98,3.3)
