exec(open('/workspace/zopt.py').read().split('def test')[0])
def score(q,r=.98,hi=.35,d=2.545,a0=.97,b0=.34,g=2,p=0,gr=48):
 x=(np.arange(gr)+.5)*q/gr
 x=np.r_[x,q+(np.arange(gr)+.5)*(2*r-2*q)/gr]
 dm=np.r_[np.full(gr,q),np.full(gr,2*r-2*q)]/gr
 o=x*pi; u=o/2; b=np.sinc(x*.5)
 a=np.where(x<q,a0-b0*(x/q)**g,hi*(1-p*(x-1)))
 t=d**1.5
 w=x[:,None]>q
 ww=w&w.T
 T=np.sum(a*b*b*dm)
 H=np.sum(((2*a-a*a)*b*b-(x>=q)*(1-b*b)*a*a)*dm)
 F=np.sum(4*a*a*np.sin(u)**2*dm)
 k=np.sum(2*a*(2*np.sinc(o/pi)-b*b)*dm)
 second=2*np.sum(a*x*dm)
 c=.55*pi/2*second
 P=lambda x:x/np.tan(x+1e-100)+(x==0)
 ko=np.where(ww,0,(P(u[:,None]-u)-P(u[:,None]+u))/2)
 ke=P(u)[:,None]*P(u)-np.where(ww,0,(P(u[:,None]-u)+P(u[:,None]+u))/2)
 dm=a*a*b*b*dm
 h=(u/(np.sin(u)**2)-1/np.tan(u))/2
 U=np.sum(dm*h*h)
 sw=np.sqrt(dm)
 def eig(K):return np.linalg.eigh(K*sw*sw[:,None])
 el,ee=eig(ke); ol,oe=eig(ko)
 return t,T,H,F,k,c,el,ol,oe.T@(h*sw)
def fj(z):
 t,T,H,F,k,c,el,ol,r=z
 # Gil-Pelaez integral E X_+ = .5 E X + (int (1-re(char))/w² dw)/pi
 u=(np.arange(4000)+.5)*.02
 lam=np.r_[el,-ol]; lam=lam[abs(lam)>1e-10]
 A=2*T-k-t*t/6
 char=np.exp(1j*u*A-.5*np.log(1-2j*u[:,None]*lam).sum(axis=1)-2*t*t*u*u*(r*r/(1+2j*u[:,None]*ol)).sum(axis=1))
 C1=.5*(A+lam.sum())+.02*np.sum((1-char.real)/u**2)/pi+1/(80*pi)
 z=(t-2*np.sqrt(c))/np.sqrt(F)
 C2=k/np.sqrt(c)/2*np.sqrt(F)*(phi(z)-z*cdf(-z))
 val=(t*t/12+H-C1-C2)/t**(2/3)
 return np.array([val,H,C1,C2,k,c,F,el[-1],ol[0],ol[-1]])
if __name__=='__main__':
 for q in [.98,.95,.9,.85,.8,.75,.7,.65]:
  opt=so.minimize(lambda v:-fj(score(q,r=.985,hi=v[0],b0=v[1],g=v[2],p=v[3],a0=1,gr=20))[0],[.25,.4,2.5,1.5],bounds=[(.1,.4),(.1,.7),(1,6),(0,.95/(1-q))],tol=1e-7)
  v=opt.x; print(q,v,fj(score(q,r=.985,hi=v[0],b0=v[1],g=v[2],p=v[3],a0=1,gr=64)).round(5),flush=True)
