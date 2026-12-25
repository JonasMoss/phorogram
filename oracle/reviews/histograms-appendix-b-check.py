import numpy as np
from math import erf
rng=np.random.default_rng(1);ph=lambda x,b:np.exp(-x*x/2/b/b)/(b*np.sqrt(2*np.pi))
# f = .5 N(-1,.3^2)+.5 N(1,1): everything in closed form
mu=np.array([-1.,1.]);sd=np.array([.3,1.]);w=np.array([.5,.5])
def mix(x,v):return sum(w[k]*ph(x-mu[k],np.sqrt(sd[k]**2+v)) for k in(0,1))
def ip(v):return sum(w[j]*w[k]*ph(mu[j]-mu[k],np.sqrt(sd[j]**2+sd[k]**2+v)) for j in(0,1) for k in(0,1))
F=mix(np.linspace(-5,5,20001),0).max();ff=ip(0);print('F',F)
for n in (20,200):
    B=[2**(-j/4) for j in range(200) if 2**(-j/4)>=1/n];R=3000 if n==20 else 800
    a2=np.array([ip(2*b*b) for b in B]);af=np.array([ip(b*b) for b in B]);Bb=a2-2*af+ff;M=Bb+1/(n*np.array(B))
    Rb=np.zeros((R,len(B)));L=Rb.copy();cv=Rb.copy();mx=0
    for r in range(R):
        k=rng.random(n)<.5;x=np.where(k,mu[0]+sd[0]*rng.normal(size=n),mu[1]+sd[1]*rng.normal(size=n));D=x[:,None]-x
        for i,b in enumerate(B):
            g2=ph(D,np.sqrt(2)*b).mean();U=(ph(D,b).sum()-n*ph(0,b))/n/(n-1);an=mix(x,b*b)
            cv[r,i]=g2-2*U;L[r,i]=g2-2*an.mean()+ff
            Rb[r,i]=((an-mix(x,0)).mean()-(af[i]-ff))+(U-af[i]-2*(an.mean()-af[i]))
            mx=max(mx,abs(cv[r,i]+ff+2*(mix(x,0).mean()-ff)-L[r,i]+2*Rb[r,i]))
    m=Bb+(1/(2*np.sqrt(np.pi)*np.array(B))-a2)/n;E=L-m
    Z=((Rb**2+E**2)/M).sum(1);h=cv.argmin(1);s=M.argmin();i=np.arange(R)
    print(n,'identity err',mx,'| mean err max z',np.abs(E.mean(0)/(E.std(0)/R**.5)).max(),'| ER^2/(4FM/n)',((Rb**2).mean(0)/(4*F*M/n)).max(),
      '| var E/(M/n)',((E**2).mean(0)/(M/n)).max(),'| (cvmean)',(M/4-F/n<=m).all()and(m<=M).all(),
      '| Mhat bound ok',(M[h]<=9*M[s]+8*F/n+288*Z).all(),'max Mhat/M*',(M[h]/M[s]).max(),'| E loss/M*',L[i,h].mean()/M[s],'| at largest b',(h==0).mean())
