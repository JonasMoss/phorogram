exec(open('/workspace/zopt2.py').read().split('if __name__')[0].replace('N=96','N=128').replace('60','50').replace('30','25'))
def trial(par,d=2.543,show=False):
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
 gamma=sigma**2/(D-6*U)
 L,U1=np.linalg.eigh([[D,sigma],[sigma,gamma]])
 v1,v2=U1[0]*np.sqrt(U)
 K0=2*T-k-t*t/6+M*X2+(J-M)*B2-2*t*v1*Z-L[0]*Z*Z
 scale=np.abs(2*t*v2)
 delta=scale**2+4*K0*L[1]
 x1=(-scale-np.sqrt(np.abs(delta)))/2/L[1]
 x2=(-scale+np.sqrt(np.abs(delta)))/2/L[1]
 C1=np.sum(np.where(delta>0,(K0-L[1])*(cdf(x2)-cdf(x1))+(scale+L[1]*x2)*phi(x2)-(scale+L[1]*x1)*phi(x1),0)*wG)
 z=(t-2*np.sqrt(c))/np.sqrt(F)
 C2=.74*k/np.sqrt(c)/2*np.sqrt(F)*(phi(z)-z*cdf(-z))
 val=(t*t/12+H-C1-C2)/d
 if show:print('val',val,'H',H,'C',C1,C2,'T,k,c',T,k,c,'Dsig',D,sigma,'F',F,'M,J',M,J)
 return -val
if __name__=='__main__':
 par=[.99,.97,.64,4];trial(par,show=True)
 for d in [2.537]:
  res=so.minimize(lambda p:trial(p,d),par,bounds=[(.8,1),(.9,1.1),(.2,1),(1,20)])
  print(res.x);trial(res.x,d,True)
  par=[res.x[0],0,0,1,*[res.x[1]-res.x[2]*x**res.x[3] for x in np.linspace(0,1,14)]]
  res=so.minimize(lambda p:trial(p,d),par,bounds=[(.8,1)]+[(0,0)]*3+[(0,1)]*(len(par)-4),tol=1e-8)
  print(res.x);trial(res.x,d,True)
