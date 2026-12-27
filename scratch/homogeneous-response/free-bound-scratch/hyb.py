from opt import *
def p(x):
 return np.cos(x)/sinc(x)
def prime(x):
 return -(1-sinc(2*x))/(x*sinc(x)**2)
def exact(eigo,eige,v,x):
 z=u/(1-u)
 b=1-2j*eigo[:,None]*z
 cf=np.exp(1j*x*z-.5*(np.sum(np.log(b),axis=0)+np.sum(np.log(1+2j*eige[:,None]*z),axis=0)+np.sum(v[:,None]**2*z**2/b,axis=0)))
 return .5*(x+np.sum(eigo)-np.sum(eige))+w@((1-cf.real)/u**2)/pi
def hyb(params,d, n=32, show=False):
 alpha,beta,am,ah,k1,k2=params
 t=d**1.5
 u1,w2=leggauss(n);u1=(u1+1)/2;w2=w2/2
 x=np.concatenate([u1*alpha,u1*(beta-alpha)+alpha])*pi/2
 w1=np.concatenate([w2*alpha,w2*(beta-alpha)])
 a=np.concatenate([am-k1*u1**4,ah-k2*u1])
 T=w1@(a*sinc(x)**2)
 H=2*T-w1[:n]@(a[:n]**2*sinc(x[:n])**2)-w1[n:]@(a[n:]**2)
 k=2*np.sum(w1*a*(sinc(2*x)*2-sinc(x)**2))
 c=.55*pi/2*2*np.sum(w1*2*x/pi*a)
 F=np.sum(w1*4*a*a*np.sin(x)**2)
 v=a*sinc(x)*np.sqrt(w1)
 vz=-v*prime(x)/2
 ko=(p(x[:,None]-x)-p(x[:,None]+x))*np.outer(v,v)/2
 ke=(np.outer(p(x),p(x))-.5*(p(x[:,None]-x)+p(x[:,None]+x)))*np.outer(v,v)
 ko[n:,n:]=0;ke[n:,n:]=0
 eig_e=np.linalg.eigvalsh(ke)
 eig_o,O=np.linalg.eigh(ko)
 cost=exact(-eig_o,-eig_e,2*t*O.T@vz,2*T-k-t*t/6)
 z=(t-2*c**.5)/F**.5
 extra=k/c**.5*F**.5*(phi(z)-z*ndtr(-z))
 risk=(t*t/12+H-cost-extra)/d
 if show: print(params,'T',T, 'H',H,'k',k,'c',c,'U',vz@vz,'e,o',np.sum(eig_e),np.sum(eig_o),'F',F,'cost',cost,'extra',extra,'risk',risk)
 return -risk
if __name__=='__main__':
 for alpha in [.99,.95,.9,.8,.7]:
  hyb([alpha,2-alpha-.0001,.97,.4,.5,.1],2.56,n=32,show=True)
 def fit(p):
  alpha,am,ah,k1,k2,r=p
  return hyb([alpha,2-alpha-r,am,ah,k1,k2],2.56,n=24)
 r=minimize(fit,[.92,.95,.4,.5,.1,.025],bounds=[(.55,.97),(.7,1),(.1,.6),(0,.8),(0,.25),(.001,.04)])
 print(r)
