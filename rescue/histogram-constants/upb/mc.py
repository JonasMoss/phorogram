import numpy as np
import scipy.fft as ff
from collections import defaultdict
rng=np.random.default_rng(2518)
dt=1/256
n=2**20
def expkern(t,x):return 1/(1+abs(t)**x)
def supergauss(t,x):return np.exp(-(abs(t)**x))
def matern(t,x):return (1+t*t/x)**(-x)
def bi(t,x):return (1+x*t*t)/(1+t*t)**2
def damp(t,x):return (1+t*t)/(1+x*t*t+t**4)
def sinc(t,x):return np.sinc(t/np.pi)**x
def stats(u,r,x):
 t=np.where((2*r*np.roll(r,1))<x)[0]
 L=np.diff(t)*dt
 ints=np.cumsum(u)*dt
 Q=np.diff(ints[t])**2/L
 b=np.sum(L**3)/(12*n*dt)
 q=np.sum(Q)/(n*dt)
 c=3*(b*q*q/4)**(1/3)
 return np.array([c,b,q,np.mean(u**2),np.mean(r**2)])
def run(reps=3):
 vals=defaultdict(list)
 t=ff.rfftfreq(n,d=dt)*2*np.pi
 z=1j*t;z[0]=1
 for i in range(reps):
  noise=ff.rfft(rng.normal(0,dt**-.5,n))
  noise[0]=0
  x=rng.exponential(dt,n)
  path=ff.irfft(noise*dt/np.where(t>0,(2j*np.sin(t*dt/2)),1))
  for fun,params in [(expkern,[1.2,1.4,1.6,1.8,2,2.2,2.5,3,4]),(matern,[.55,.7,.85,1.2,1.5,2,4,8]),(supergauss,[1,1.5,2,2.5,3]),(bi,[-.5,0,.5,1.4]),(sinc,[1,2,3])]:
   for p in params:
    g=fun(t,p)*noise
    u=-ff.irfft(g)
    r=path-ff.irfft(g/z)
    vals[fun.__name__+' '+str(p)].append(stats(u,r,x))
 for k,v in vals.items():print(k,np.mean(v,0),np.std(v,0)[0]/reps**.5)
if __name__=='__main__':run(4)
