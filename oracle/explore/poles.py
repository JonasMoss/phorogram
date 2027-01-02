"""Density Beta(a,2) near a pole: n^(2/3) times the exact loss of free bins, for n = 1e4, 1e6, 1e8, 1e10. Run: python3 poles.py"""
import numpy as np
from scipy.stats import beta as Be
from scipy.special import betaln
# edges in log x, so that bins near a pole can be very short. density Beta(a,2)
def run(a,b=2.0):
    u=np.linspace(-120,0,1200001)[:-1];x=np.exp(u);z=-np.expm1(u);c=np.exp(-betaln(a,b))
    f=c*x**(a-1)*z**(b-1);d=f*np.abs((a-1)/x-(b-1)/z)
    th=(c*x**(a-3)*z**(b-3)*((a-1)*z-(b-1)*x)**2)**(1/3)*x;T=np.concatenate([[0],np.cumsum((th[1:]+th[:-1])/2*np.diff(u))])
    J=np.trapezoid((f*d)**(2/3)*x,u);f2=np.exp(betaln(2*a-1,2*b-1)-2*betaln(a,b));o=[]
    for n in (1e4,1e6,1e8,1e10):
        best=9
        for k in np.unique(np.geomspace(4,40*(n/1e3)**(1/3),60).astype(int)):
            e=np.exp(np.interp(np.linspace(0,1,k+1),T/T[-1],u));e[0],e[-1]=0,1
            p=np.diff(Be.cdf(e,a,b));h=np.diff(e);best=min(best,f2-np.sum(p*p/h)+np.sum(p*(1-p)/h)/n)
        o.append(round(float(n**(2/3)*best),3))
    print(a,'0.8255J=%.3f'%(.8255*J),o)
for a in (1.25,.95,.9,.85,.8):run(a)
