# law of Q on Brownian motion (local units, tent bump on [0,1]) and the variance of the mixture
import numpy as np
from scipy.special import erfcx
rng=np.random.default_rng(3)
# geometric-type grid of knots: fine near the bump, coarse far out
def grid():
    left=-np.concatenate([[0],np.geomspace(0.02,400,60)])[::-1]
    right=1+np.concatenate([[0],np.geomspace(0.02,400,60)])
    return np.unique(np.concatenate([left,np.linspace(0,1,41),right]))
x=grid();n=len(x)
u=np.clip(x,0,1)
I1=np.where(u<.5,np.sqrt(3)*u**2,np.sqrt(3)*(.5-(1-u)**2))      # int beta
I2=np.where(u<.5,3*4*u**3/3,1-3*4*(1-u)**3/3)                    # int beta^2
assert abs(I2[-1]-1)<1e-12
h=x[None,:]-x[:,None]+np.eye(n)
bias=(I2[None,:]-I2[:,None])-(I1[None,:]-I1[:,None])**2/h
def Q(al,X):
    R=len(X);C=np.empty((R,n));a2=al*al
    C[:,0]=a2*I2[0]
    for j in range(1,n):
        c=C[:,:j]+(X[:,j,None]-X[:,:j])**2/h[:j,j]+a2*bias[:j,j]
        C[:,j]=np.minimum(a2*I2[j],c.min(1))
    return (C+a2*(1-I2)).min(1)
R=20000
dW=rng.standard_normal((R,n-1))*np.sqrt(np.diff(x));X=np.concatenate([np.zeros((R,1)),np.cumsum(dW,1)],1)
# functions of r=sqrt(tau): 2x=|Z|
z=np.linspace(0,12,24001);xx=z/2;dz=z[1]-z[0]
mu=np.sqrt(np.pi)/2*erfcx(xx);q2=1-2*xx*mu   # int e^{-l^2-2lx}; 2 int l e^{..}=1-2x mu
m0=np.sqrt(np.pi/2)
phi=2*q2+2*mu**2-4*m0*mu;dens=2*np.exp(-z*z/2)/np.sqrt(2*np.pi)
F1=np.concatenate([[0],np.cumsum((2*(mu[0]-mu)*dens)[:-1])*dz]);F2=np.concatenate([[0],np.cumsum(((phi[0]-phi)*dens)[:-1])*dz])
print('check full pinning, D should be 0:',F2[-1]-F1[-1]**2,'phi slope at 0',(phi[1]-phi[0])/xx[1])
D=F2-F1**2;i=D.argmax();print('fixed threshold: best D',D[i],'at tau',z[i]**2)
for al in (.1,.16,.5,1,1.5,2,2.5,3,3.5,4,5,6,8):
    q=Q(al,X);tau=np.maximum(al*al-q,0);r=np.sqrt(tau);A1=np.interp(r,z,F1);A2=np.interp(r,z,F2)
    d=A2.mean()-A1.mean()**2;se=(A2-2*A1.mean()*A1).std()/R**.5
    print(al,'mean tau %.4f'%tau.mean(),'P(pinned) %.4f'%np.interp(r,z,np.concatenate([[0],np.cumsum(dens[:-1])*dz])).mean(),'D %.5f (%.5f)'%(d,se),'V %.4f'%(2-np.pi/2+d))
for al in (.5,1.,2.):
    q=Q(al,X);r=np.sqrt(np.maximum(al*al-q,0));A1=np.interp(r,z,F1).mean();print('alpha',al,'mean of L',m0+A1)
