import numpy as np
from scipy.special import ndtr
import math,time
def grids(step,stop=5.):
 a=np.arange(-stop,stop,step)
 p=ndtr(a+step)-ndtr(a)
 x=(np.exp(-a*a/2)-np.exp(-(a+step)**2/2))/p/np.sqrt(2*np.pi)
 return x,p
def tails(b,x):
 e=np.exp(-x*x/2)
 j=np.sqrt(2*np.pi)*ndtr(-x)
 first=x*e+j
 second=(x*x+2)*e
 one=(e+b*j)/2
 mixed=(first+b*e)/2
 two=one-(second/3-b*b*e-(x**3/3-b*b*x)*j)/4
 return np.stack((e,first,second,one,mixed,two))
drifts=np.array([-8,-5,-4,-3,-2.5,-2,-1.75,-1.5,-1.25,-1,-.75,-.5,-.25,0,.25,.5,1,2,4])
def setup(y_rate=8,zrate=4,grate=4,crate=8,n=32):
 z,pz=grids(1/zrate)
 g,pg=grids(1/grate)
 b=drifts[:,None]
 c=abs(b)+np.arange(n+1)[None,:]/crate
 c=-2*np.log(np.arange(.125,1,.25/n)) if False else c
 c[:,-1]=50
 dc=-np.diff(tails(b,c),axis=-1)/np.exp(-b*b/2)
 probs=dc[0]
 cv,cc,p,cp,pp=dc[1:]/probs
 m=(cv+b)/2
 gl,pl=grids(1.0,4.)
 d=np.sqrt(gl**2+(cv[...,None]**2-b[...,None]**2))
 weights=(1-b[...,None]*gl/(cv[...,None]*d))*pl
 t=2*m[...,None]/(d+gl)
 u=t*t/(1+t*t)
 p=(u.reshape(len(b),-1))
 c=np.repeat(c,len(gl),axis=-1)
 c=c[:,:-len(gl)+1]
 probs=(probs[...,None]*weights).reshape(len(b),-1)
 m=np.repeat(m,len(gl),axis=-1)
 n*=len(gl)
 vm=vu=mu=0; sig=np.sqrt(p)
 s=np.array([1.,-1.])[:,None,None]; z=z[:,None,None,None]; v=z-s*b
 x=s*m+v*p
 vx=vm+v*v*vu+2*s*v*mu
 xu=s*mu+v*vu
 h=1+p
 inv=1/h
 aa=inv+vu*inv*inv/2
 dd=2*aa*x-xu*inv
 ff=aa*x*x-xu*x*inv+vx+((z-x)*(z-x)+p)/2
 cross=2*p*z-h*x-xu
 cube=(h*h*h+(4+2*p)*vu)/12
 length=h
 y=np.arange(-5,5+0.1/y_rate,1/y_rate)
 def lin(loc):
    i=np.clip((loc-y[0])*y_rate,0,len(y)-2).astype(int)
    return i, (loc-y[i])*y_rate
 i,dt=lin(z[...,None]-x[...,None]+sig[...,None]*g)
 idx0,dt0=lin(z[:,0,0,0])
 idx1,dt1=lin(g)
 def operator(W,t,target,price,clip):
    p=(W[1:]-W[:-1])
    EP=(W[i]+p[i]*dt)@pg
    beta=(p[i]@pg)*y_rate
    ep0=W[idx0]+p[idx0]*dt0
    ep1=(W[idx1]+p[idx1]*dt1)@pg
    y0=y[:,None]
    z0=z[:,0,0,0]
    q0=y0**2/2+t*y0+z0*z0/2+ep0-t*t/12-target
    q1=y0*z0+z0*z0/2+2*t*y0+ep1+.5-t*t*8/12-2*target
    baseline=np.maximum(q0,q1)
    result=[]
    d=dd+t*length
    f=ff+t*cross-t*t*cube-target*length+EP
    for yj,base in zip(y,baseline):
        vals=(aa-.5)*yj*yj+d*yj+f
        calc=np.maximum(base[:,None,None,None],vals)
        best=(calc@np.ones(n)) if False else np.sum(calc*probs,axis=-1)
        ans0=np.max(best,axis=(1,2))
        if clip!=0:
            K=(yj+x)/h
            M0=(c[:,:-1]+b)/2
            s1=2*M0+s*(K+yj-z-t-beta)
            s2=2*M0+s*(yj+z-2*t-beta)-2*b
            unsafe=np.minimum(s1,s2)-1/y_rate
            pen=np.minimum(0,unsafe)**2/4
            if clip==2:
               pen=np.where(unsafe<0,1e5,0)
            if clip==3:
               pen=0
            if clip==4:
               ave=s*(2*K+x-z-t*h-beta)-1/y_rate
               var=4*vx+(t+K)**2*vu-4*(t+K)*xu
               # deterministic ycenter hold k. 
               pen=np.minimum(pen,(np.minimum(0,ave)**2+var)/4)
            a=np.maximum(base[:,None,None,None],vals-pen)
            bj=np.argmax(np.sum(a*probs,axis=-1),axis=-1)
            choices=a[np.arange(len(pz))[:,None],np.arange(2),bj]
            weights=probs[bj]
            ans1=np.sum(np.maximum(choices[:,0,:,None],choices[:,1,None,:])*weights[:,0,:,None]*weights[:,1,None,:],axis=(1,2))
            ans0=np.maximum(ans1,ans0)
        result.append(ans0@pz-price)
    return np.array(result)
 def calc(d,price,clip,first=None):
   W=np.zeros(len(y)) if first is None else first[0]
   target=2.5 if first is None else first[1]
   for it in range(9):
      nxt=operator(W,d**1.5,target,price,clip)
      target+=nxt[len(y)//2]/1.35
      W=nxt-nxt[len(y)//2]
   return W,target
 return calc
if __name__=='__main__':
 c=setup(n=12,crate=4,y_rate=5,zrate=3)
 for d in [1.1,1.2,1.3,1.4]:
   for clip in [0,2]:
      W,t=c(d,0,clip)
      print(d,clip,t,t/d,2.159-t/d,'convex',np.diff(W,2).min(),flush=True)
