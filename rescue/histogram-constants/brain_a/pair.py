import numpy as np
n=32
a=np.arange(n)
b=np.r_[-np.arange(1,n),a]
c,d=b*(b+1),b*(b-1)
s=(-1.)**b
def cum(x):
 x=np.atleast_1d(x)
 def mat(a):
  a1=a[None,:,None]
  a2=a[None,None,:]
  tmp=np.exp(-a*x[:,None])
  return np.where(a1==a2,(1-a1*x[:,None,None])*tmp[:,:,None],(a2*tmp[:,None,:]-a1*tmp[:,:,None])/np.where(a1==a2,1,a2-a1))
 return (mat(c)*mat(d)*s[:,None]*s[None,:]).sum(axis=(1,2))
def bar(x):
 return cum(x)-1+2*(1+2*x)*np.exp(-2*x)
if __name__=='__main__':
 from scipy.integrate import quad
 for k in [0,.25,.5,.75,.85,.9,.95,1.,1.1,1.2,1.3,1.5,2]:
  print(k, bar(k),cum(k),quad(lambda x: 2*x*bar(x)[0],k,10)[0],quad(lambda x: 2*x*cum(x/np.sqrt(2))[0],0,k)[0])
