import numpy as np
from scipy import stats
from numpy.polynomial import polynomial as P
from math import factorial
C={1:1/12,2:1/720,3:1/30240}
# check C_s = int (B_s/s!)^2
from scipy.special import bernoulli
from math import comb
for s in (1,2,3):
  B=bernoulli(s); B[1]=-.5 if s>=1 else 0
  c=[comb(s,k)*B[s-k] for k in range(s+1)]
  i=P.polyint(P.polymul(c,c)); print(s,(P.polyval(1,i))/factorial(s)**2,C[s])
N=400000
x=(np.arange(N)+.5)/N; x=x*x*(3-2*x); w=(6*((np.arange(N)+.5)/N)*(1-(np.arange(N)+.5)/N))/N
u=(np.arange(N)+.5)/N; xr=(1-u)**2*(3-2*(1-u)) # 1-x without cancellation
def beta(a,b):
  from math import gamma,perm
  Z=gamma(a+b)/gamma(a)/gamma(b)
  g=lambda y,p,k:(perm(p,k)*y**(p-k) if p>=k else 0*y)
  return [Z*sum(comb(k,j)*g(x,a-1,j)*(-1)**(k-j)*g(xr,b-1,k-j) for j in range(k+1)) for k in range(4)]
def pol(c): return [P.polyval(x,P.polyder(c,k)) if k else P.polyval(x,c) for k in range(4)]
def mix(l):
  o=[0,0,0,0]
  for p,m,s in l:
    if s is None: o=[o[0]+p,o[1],o[2],o[3]];continue
    z=(x-m)/s; g=p*np.exp(-z*z/2)/s/np.sqrt(2*np.pi)
    h=[g,-z*g/s,(z*z-1)*g/s**2,-(z**3-3*z)*g/s**3]; o=[u+v for u,v in zip(o,h)]
  t=(o[0]*w).sum(); return [u/t for u in o]
L={'1/2+x^2 mix (1+3x^2)/2':pol([.5,0,1.5]),'3x^2':pol([0,0,3]),'5x^4':pol([0,0,0,0,5]),'7x^6':pol([0]*6+[7]),
'Beta(2,2)':beta(2,2),'Beta(3,3)':beta(3,3),'Beta(4,4)':beta(4,4),'Beta(4,8)':beta(4,8),'Beta(4,20)':beta(4,20),'Beta(10,10)':beta(10,10),
'N(.5,.15)':mix([(1,.5,.15)]),'N(.5,.05)':mix([(1,.5,.05)]),
'bimodal .3/.7 sd .08':mix([(.5,.3,.08),(.5,.7,.08)]),'unequal .3 sd.1,.75 sd.03':mix([(.7,.3,.1),(.3,.75,.03)]),
'claw-ish 5 peaks':mix([(.5,.5,.15)]+[(.1,.5+.15*(k/2-1),.015) for k in range(5)]),
'.9 flat+.1 N(.5,.05)':mix([(.9,0,None),(.1,.5,.05)]),'.9 flat+.1 N(.5,.02)':mix([(.9,0,None),(.1,.5,.02)]),'.9 flat+.1 N(.5,.005)':mix([(.9,0,None),(.1,.5,.005)]),
'.9 N(.5,.15)+.1 N(.5,.01)':mix([(.9,.5,.15),(.1,.5,.01)]),
'1+.7cos8pix':[1+.7*np.cos(8*np.pi*x),-.7*8*np.pi*np.sin(8*np.pi*x),-.7*(8*np.pi)**2*np.cos(8*np.pi*x),.7*(8*np.pi)**3*np.sin(8*np.pi*x)]}
n=1000
print('ratio free/equal for s=1,2,3 ; then [intervals free, equal] at n=1000 and 1e5')
for k,o in L.items():
  out=[]
  for s in (1,2,3):
    a=1/(2*s+1);d2=o[s]**2;E=(d2*w).sum();f=np.maximum(o[0],1e-300)
    if E<1e-9: out.append('   -  ');continue
    R=((d2/E)**a*f**(1-a)*w).sum()
    with np.errstate(over='ignore'): A=(2*s*C[s]*d2/f)**a
    A=(A*w).sum();Q=(2*s*C[s]*E)**a
    out.append(f'{R:.3f} [{A*n**a:5.1f} {Q*n**a:5.1f} | {A*1e5**a:5.1f} {Q*1e5**a:5.1f}] need x{R**(-1/(1-a)):.2f} n')
  print(f'{k:28s}',' ; '.join(out))
