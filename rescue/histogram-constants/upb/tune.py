"""Exploratory quadrature for the baseline tilt. These numbers are NOT certified."""
from math import pi
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.optimize import minimize, minimize_scalar
from scipy.interpolate import CubicSpline

nodes, weights = leggauss(64)
s = ((nodes[:,None]+1)/2)**2
v = (1-s)*((nodes[None,:]+1)/2)**2
w = weights[:,None]*(nodes[:,None]+1)*weights[None,:]*(nodes[None,:]+1)*(1-s)/2
coefs = [w, w*(s+v), w*s*v]

def moments(x, rank):
    def S(y):
        return np.sinh(x*y)/x if x else y
    prod = np.sqrt(S(s)*S(v)*S(1-s)*S(1-v))/S(1.)
    rho2 = S(s)*S(v)/(S(1-s)*S(1-v))
    rem = 3-8/pi
    result = 8/pi
    for k, h in enumerate([4/(3*pi),1/(15*pi)][:rank-1]):
        result += h*rho2**(k+1)
        rem -= h
    flat = prod*(result+rem*rho2**rank)
    return np.array([(flat*c).sum() for c in coefs])

cut = 4*(29/32)**2
def tail(t):
    u=t/np.sqrt(8)
    d=t*t*(u/np.tanh(u)+t/2)
    p=t**1.5*(1+t)
    v=(p*p/2)**(1/3)
    return (t*t-cut*cut)/(12*pi*np.sqrt(t))*np.sqrt(2*pi)*p/np.sqrt(1+t/4)*np.exp(t+p*p/(4*d)-2.338*v)*(1+3*np.exp(-1.562*v))

def run(rank):
    xs=np.linspace(0,16,385)
    m=CubicSpline(xs,np.array([moments(x,rank) for x in xs]))
    def logf(t,eta):
        x=t*np.sqrt(2+t*eta)
        a,b,d=m(x)
        num=t**3/2*(eta*1.5*(x/np.tanh(x)-1)/x**2-(4*a+2*t*b+t*t*d)/(4+t))
        return 1.5*np.log(x/np.sinh(x))+t-np.log1p(t/4)/2+num
    base=cut**2/12+quad(tail,cut,14)[0]+63*np.exp(-20)/4
    def b(coeff):
        def integrand(u):
            t=cut*u*u
            if coeff is None:
                z=-minimize_scalar(lambda q:-logf(t,q),bounds=(.7,1.5),method='bounded').fun
            else:
                z=logf(t,np.polyval(coeff,t))
            return (cut**2-t**2)*np.exp(z)
        return base-np.sqrt(cut)/(6*pi)*quad(integrand,0,1)[0]
    opt=minimize(lambda x:b(x)*1e5,[.096,.84],method='Nelder-Mead',tol=1e-6)
    print('Hermite rank',2*rank,' b at η=.84+.096t',b([.096,.84]),' optimized',opt.x,b(opt.x),'pointwise',b(None))
for r in (1,2,3):
    run(r)
