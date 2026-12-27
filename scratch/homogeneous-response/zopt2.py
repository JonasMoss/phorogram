import numpy as np
import scipy.optimize as so
import scipy.special as sp
from math import pi
N=96
gr=np.linspace(0,1,N+1)
x=(gr[1:]+gr[:-1])/2
p=lambda x:1/np.sinc(x/np.pi)*np.cos(x)
gh0,ww0=np.polynomial.hermite.hermgauss(60)
gh,ww=gh0*np.sqrt(2),ww0/np.sqrt(np.pi)
X2=gh[:30,None,None]**2;B2=gh[None,:30,None]**2;Z=gh[None,None,:]
wG=4*ww[:30,None,None]*ww[None,:30,None]*ww[None,None,:]
phi=lambda x:np.exp(-x*x/2)/np.sqrt(2*np.pi)
cdf=lambda x:sp.ndtr(x)
def test(par,d=2.546,show=False):
 rho,A,B,g=par[:4]
 t=d**1.5
 omega=x*rho*pi
 u=omega/2
 a=A-B*x**g
 if len(par)>4:a=np.interp(x,np.linspace(0,1,len(par[4:])),par[4:])
 b=np.sinc(u/pi)
 T=np.mean(a*b*b)*rho
 H=np.mean((2*a-a*a)*b*b)*rho
 F=np.mean(4*a*a*np.sin(u)**2)*rho
 k=np.mean(2*a*(2*np.sinc(omega/pi)-b*b))*rho
 second=a[-1]+np.sum((a[:-1]-a[1:])*gr[1:-1]**2)
 c=.55*rho**2*pi/2*second
 ko=(p(u[:,None]-u)-p(u[:,None]+u))/2
 ke=p(u)[:,None]*p(u)-(p(u[:,None]-u)+p(u[:,None]+u))/2
 dm=a*a*b*b*rho/N
 h=(u/(np.sin(u)**2)-1/np.tan(u))/2
 U=np.sum(dm*h*h)
 K=ko@(dm*h)
 D=np.sum(K*dm*h)/U
 sigma=np.sqrt(np.sum((K-D*h)**2*dm)/U)
 M=np.sqrt(np.sum((ke**2*dm)*dm[:,None]))
 J=np.sum(ke.diagonal()*dm)
 K0=2*T-k-t*t/6+M*X2+(J-M)*B2-2*t*np.sqrt(U)*Z-D*Z*Z
 scale=np.abs(2*sigma*Z)
 zd=K0/scale
 C1=np.sum((K0*cdf(zd)+scale*phi(zd))*wG)
 z=(t-2*np.sqrt(c))/np.sqrt(F)
 C2=k/np.sqrt(c)/2*np.sqrt(F)*(phi(z)-z*cdf(-z))
 val=(t*t/12+H-C1-C2)/d
 if show:print('val',val,'H',H,'C',C1,C2,'T,k,c',T,k,c,'Dsig',D,sigma,'F',F,'M,J',M,J)
 return -val
if __name__=='__main__':
 par=[.99,.97,.64,4];test(par,show=True)
 for d in [2.546,2.538,2.52]:
  res=so.minimize(lambda p:test(p,d),par,bounds=[(.8,.9999),(.9,1),(.2,1),(1,20)])
  print(res.x);test(res.x,d,True)
