from priceopt import *
def Rm(z,mu=.36):
 t,s,c,p,b,M,t2,M2,t3=z
 a=P((b*w)**2)/(1+t*w*w+s*w**4)
 cost=np.sum(a*a*(1+t*w*w+s*w**4))*.01/Pi
 sigma=np.sqrt(np.sum((w*a)**2)*.01/Pi)
 def ext(M):
  q=M/sigma
  return 2*sigma**2*((1-q*q)*ndtr(-q)+q*np.exp(-q*q/2)/np.sqrt(2*Pi))
 extra=(t2-t)*ext(M)+(t3-t2)*ext(M2)
 low=2*.01/Pi*np.array([sum(a*w**(2*i)) for i in range(4)])*np.array([1,-1/12,1/360,-1/20160])
 F=lambda t:l*l/12*(1+c/t)**2/(1+l*l/(12*t)+l**4/(60*t*l*l+2520*s))-c*c/t
 return np.maximum.reduce([F(t),F(t2)-(t2-t)*M*M,F(t3)-(t2-t)*M*M-(t3-t2)*M2*M2])+p*(1/l-mu)-cost-extra+np.maximum.reduce([np.polyval(low[::-1],l*l),.95/l*(l>=5),0*l])
if __name__=='__main__':
 res=minimize(lambda z:-min(Rm(z)),[.36,1.3,.655,3.2,2.79,.255,.88,.4,1.68],method='Nelder-Mead',options={'maxiter':1000})
 print(res.x,-res.fun)
 yy=Rm(res.x)
 print(l[1:-1][(yy[1:-1]<yy[:-2])&(yy[1:-1]<yy[2:])])
 for x in [1,1.5,2,2.5,2.8,3,3.5,4,5,6,10,100]:print(x,yy[np.argmin(abs(l-x))])
