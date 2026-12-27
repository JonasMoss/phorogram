from numpy import *
import scipy.integrate as si
import scipy.optimize as so
import scipy.special as sp
def av(t,w):
 return si.quad(lambda x:w(t+x*x)*sqrt(2/pi)*exp(-x*x*(2*t+x*x)**2/2),0,7)[0]
def upper(w,b):
 return si.quad(lambda t:2*w(t)*(sp.ndtr(-t**1.5)-exp(-t**3/2)*sp.erfcx((t+b)*sqrt(t/2))/2),0,6)[0]+1/(2*b)
import math
def d(t,v):
 return 1/(4*t*t+v[0]*exp(v[1]*t+v[2]*t*t)+v[3]*t+v[4])
def optim(ts):
 x,y=polynomial.legendre.leggauss(180)
 x=(x+1)*1.25
 y=y*1.25
 t=ts[:,None];s=x**2
 mat=y*sqrt(2/pi)*exp(-s*(2*t+s)**2/2)
 def cons(v): return (mat*(d(t+s,v)-s)).sum(axis=1)
 x2,y2=polynomial.legendre.leggauss(220)
 x2=(x2+1)*1.3;t2=x2**2;y2=y2*2.6*x2
 def func(v):
  b=v[-1]
  return (y2*2*(2*t2+d(t2,v))*(sp.ndtr(-t2**1.5)-exp(-t2**3/2)*sp.erfcx((t2+b)*sqrt(t2/2))/2)).sum()+1/(2*b)
 r=so.minimize(func,[.5,-1,-1,0,1,2],constraints={'type':'ineq','fun':cons},bounds=[(-4,4),(-10,4),(-10,-.05),(-3,0),(-2,3),(1,5)],options=dict(ftol=1e-12))
 print(r)
 print(list(zip(ts[::4],cons(r.x)[::4])))
 return r.x
v=optim(arange(0,5,.05))
print(upper(lambda t:2*t+d(t,v),v[-1]))
for t in arange(0,3,.2):
 print(t,d(t,v),av(t,lambda u:2*u+d(u,v)))
