import scipy as sp
import numpy as np
import scipy.stats
import scipy.special
from scipy.integrate import quad
from pathlib import Path
source=Path('oracle/sim/homogeneous/check-lag.py').read_text()
rows=source[source.index('# d, target'):]
exec(source[:source.index('# d, target')])
b0=bernstein
def bernstein(f,a,b):
    s=b0(f,a,b)
    n=len(s)-1
    for i in (3,5,10):
        t=Q(i,11)
        assert f((1-t)*a+t*b)==sum(comb(n,j)*t**j*(1-t)**(n-j)*s[j] for j in range(n+1))
    return s
gp=gap_charge
def gap_charge(variance,y):
    cost=gp(variance,y)
    s,z=np.sqrt(float(variance)),float(y)
    target=quad(lambda x: max(-z-s*x,0)**2*np.exp(-x*x/2)/np.sqrt(2*np.pi),-np.inf,-z/s,epsabs=1e-13)[0]
    assert float(cost)>=target-1e-13
    return cost
pg=paired_gain
def paired_gain(d,l0,rho,k,cap,variance):
    val=pg(d,l0,rho,k,cap,variance)
    D,L,P,K,M=map(float,(d,l0,rho,k,cap))
    def filt(x): return K*(P*max(0,D-abs(x))/D**2+(1-P)*max(0,L-abs(x))/L**2)
    def f(x): return filt(x+D)-filt(x)
    def covariance(z):
        pts=sorted({x+y-t for x in [-L,-D,0,D,L] for y in [0,-D] for t in [0,z]})
        return sum(quad(lambda x:f(x)*f(x+z),a,b,epsabs=1e-14)[0] for a,b in zip(pts,pts[1:]))
    c0,c1,c2=[covariance(z) for z in [0,D/2,D]]
    assert abs(c0-float(variance))<1e-12
    a,b=np.sqrt((3*c0+c2-4*c1)/2),np.sqrt((c0-c2)/2)
    def gain(t):
        q=(a*np.cos(t)-b*np.sin(t))**2/2
        return q*(-np.expm1(-M/q)) if q>0 else 0
    target=quad(gain,0,np.pi/2,epsabs=1e-14)[0]*2/np.pi
    print(f"Exact dimer at {D} = {target:.9g}, certified {float(val):.9g}")
    assert float(val)<target
    return val
exec(rows)
