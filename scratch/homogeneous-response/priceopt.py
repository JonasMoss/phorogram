from pbound import *
from scipy.special import ndtr
def Rt(z,mu=.355):
 t,s,c,p,b,M,t2=z
 a=P((b*w)**2)/(1+t*w*w+s*w**4)
 cost=np.sum(a*a*(1+t*w*w+s*w**4))*.01/Pi
 sigma=np.sqrt(np.sum((w*a)**2)*.01/Pi)
 q=M/sigma
 extra=(t2-t)*2*sigma**2*((1-q*q)*ndtr(-q)+q*np.exp(-q*q/2)/np.sqrt(2*Pi))
 low=2*.01/Pi*np.array([sum(a*w**(2*i)) for i in range(4)])*np.array([1,-1/12,1/360,-1/20160])
 F=lambda t:l*l/12*(1+c/t)**2/(1+l*l/(12*t)+l**4/(60*t*l*l+2520*s))-c*c/t
 return np.maximum(F(t),F(t2)-(t2-t)*M*M)+p*(1/l-mu)-cost-extra+np.maximum(np.polyval(low[::-1],l*l),0)
if __name__=='__main__':
 res=differential_evolution(lambda z:-min(Rt(z)),[(.1,1.25),(.1,2),(.4,.9),(1,5),(2.5,2.9),(.1,.7),(1.3,3)],tol=1e-6)
 print(res.x,-res.fun)
 yy=Rt(res.x)
 print(l[1:-1][(yy[1:-1]<yy[:-2])&(yy[1:-1]<yy[2:])])
 for x in [1,1.5,2,2.5,2.8,3,3.5,4,5,6,10,100]:print(x,yy[np.argmin(abs(l-x))])
