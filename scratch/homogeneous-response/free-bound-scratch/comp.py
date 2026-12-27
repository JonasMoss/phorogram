from hyb import *
def cmp(alpha,am,k1,d=2.55):
 t=d**1.5; x=u*alpha*pi/2;a=am-k1*u**4;v=a*sinc(x)*np.sqrt(w*alpha)
 vz=-v*prime(x)/2
 ko=(p(x[:,None]-x)-p(x[:,None]+x))*np.outer(v,v)/2
 ke=(np.outer(p(x),p(x))-.5*(p(x[:,None]-x)+p(x[:,None]+x)))*np.outer(v,v)
 U=vz@vz;J=np.trace(ke);D=vz@ko@vz/U;S=np.linalg.norm(ko@vz)**2/U-D**2
 M=np.linalg.norm(ke);H=w@((2*a-a*a)*alpha*sinc(x)**2)
 k=2*np.sum(w*alpha*a*(sinc(2*x)*2-sinc(x)**2))
 T=w@(a*sinc(x)**2)*alpha;c=.55*pi/2*2*np.sum(w*alpha*2*x/pi*a)
 F=np.sum(w*alpha*4*a*a*np.sin(x)**2)
 z=(t-2*c**.5)/F**.5
 extra=k/c**.5*F**.5*(phi(z)-z*ndtr(-z))
 print('H',H,'T',T,'k',k,'c',c,'J',J,'U',U,'D',D,'S',S,'M',M,'extra',extra)
 for m in [M,J]:
  for r in [D,6*U]:
   for ss in ([S,0] if r==D else [0]):
    eo,O=np.linalg.eigh(np.array([[r,np.sqrt(ss)],[np.sqrt(ss),0]]))
    cost=exact(-eo,-np.array([m,J-m]),2*t*O.T@np.array([np.sqrt(U),0]),2*T-k-t*t/6)
    print(m,r,ss,'cost',cost,'risk',(t**2/12+H-cost-extra)/d)
if __name__=='__main__':cmp(.9965,.963,.614)
