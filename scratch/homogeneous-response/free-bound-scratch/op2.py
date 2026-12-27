from hyb import *
def fit(arr,d=2.55,show=False):
 alpha,am,k1,k2=arr;t=d**1.5;x=u*alpha*pi/2;a=am-k1*u**4-k2*u**12;v=a*sinc(x)*np.sqrt(w*alpha)
 vz=-v*prime(x)/2
 ko=(p(x[:,None]-x)-p(x[:,None]+x))*np.outer(v,v)/2
 ke=(np.outer(p(x),p(x))-.5*(p(x[:,None]-x)+p(x[:,None]+x)))*np.outer(v,v)
 U=vz@vz;J=np.trace(ke);D=vz@ko@vz/U;S=np.linalg.norm(ko@vz)**2/U-D**2
 M=np.linalg.norm(ke);H=w@((2*a-a*a)*alpha*sinc(x)**2)
 k=2*np.sum(w*alpha*a*(sinc(2*x)*2-sinc(x)**2))
 T=w@(a*sinc(x)**2)*alpha;c=.55*pi/2*2*np.sum(w*alpha*2*x/pi*a)
 F=np.sum(w*alpha*4*a*a*np.sin(x)**2)
 z=(t-2*c**.5)/F**.5
 extra=k/c**.5*F**.5*(phi(z)-z*ndtr(-z))/2
 eo,O=np.linalg.eigh(np.array([[D,np.sqrt(S)],[np.sqrt(S),0]]))
 cost=exact(-eo,-np.array([M,J-M]),2*t*O.T@np.array([np.sqrt(U),0]),2*T-k-t*t/6)
 risk=(t*t/12+H-cost-extra)/d
 if show: print(arr,'H',H,'T',T,'k',k,'c',c,'J',J,'U',U,'D',D,'S',S,'M',M,'extra',extra,'F',F,'cost',cost,'risk',risk)
 return -risk
if __name__=='__main__':
 u,w=leggauss(96);u=(u+1)/2;w=w/2
 for q in [0,.8]:
  r=minimize(fit,[.995,.974,.56,.1],bounds=[(.9,.9999),(.6,1),(0,.8),(0,q)])
  fit(r.x,show=True)
