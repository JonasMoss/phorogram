"""Equal bins against free widths: R^(1/3)/J for named densities, and exact mean losses at finite n.

R = int f'^2, J = int (f|f'|)^(2/3). Run: python3 ratio.py (about a minute). picture.py draws ../../entries/equal-free.svg."""
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import gamma as G, beta
from scipy.stats import norm
def mw():
    N=lambda *c:np.array(c,float)
    return {
 'Normal':N((1,0,1)),
 'Skewed':N((1/5,0,1),(1/5,1/2,2/3),(3/5,13/12,5/9)),
 'Strongly skewed':N(*[(1/8,3*((2/3)**l-1),(2/3)**l) for l in range(8)]),
 'Kurtotic':N((2/3,0,1),(1/3,0,.1)),
 'Outlier':N((1/10,0,1),(9/10,0,.1)),
 'Bimodal':N((.5,-1,2/3),(.5,1,2/3)),
 'Separated bimodal':N((.5,-1.5,.5),(.5,1.5,.5)),
 'Skewed bimodal':N((.75,0,1),(.25,1.5,1/3)),
 'Trimodal':N((.45,-1.2,.6),(.45,1.2,.6),(.1,0,.25)),
 'Claw':N((.5,0,1),*[(.1,l/2-1,.1) for l in range(5)]),
 'Double claw':N((.49,-1,2/3),(.49,1,2/3),*[(1/350,(l-3)/2,.01) for l in range(7)]),
 'Asymmetric claw':N((.5,0,1),*[(2.**(1-l)/31,l+.5,2.**-l/10) for l in range(-2,3)]),
 'Asymmetric double claw':N(*[(.46,2*l-1,2/3) for l in range(2)],*[(1/300,-l/2,.01) for l in range(1,4)],*[(7/300,l/2,.07) for l in range(1,4)]),
 'Smooth comb':N(*[(2.**(5-l)/63,(65-96*.5**l)/21,32/63/2**l) for l in range(6)]),
 'Discrete comb':N(*[(2/7,(12*l-15)/7,2/7) for l in range(3)],*[(1/21,2*l/7,1/21) for l in range(8,11)])}
def grid(c,m=3000):
    g=[mu+s*np.linspace(-8,8,m) for _,mu,s in c];return np.unique(np.concatenate(g))
def ff(c,x):
    f=sum(w*norm.pdf(x,mu,s) for w,mu,s in c);d=sum(-w*(x-mu)/s**2*norm.pdf(x,mu,s) for w,mu,s in c);return f,d
def RJ(c):
    x=grid(c);f,d=ff(c,x);return np.trapezoid(d*d,x),np.trapezoid((f*abs(d))**(2/3),x)
def risk(c,e,n):
    "exact mean loss with edges e (covering all the mass)"
    F=sum(w*norm.cdf(e,mu,s) for w,mu,s in c);p=np.diff(F);h=np.diff(e)
    w,mu,s=c.T;sg=np.sqrt(s[:,None]**2+s[None]**2);f2=(w[:,None]*w[None]*norm.pdf(mu[:,None]-mu[None],0,sg)).sum()
    return f2-np.sum(p*p/h)+np.sum(p*(1-p)/h)/n
def span(c): return min(mu-6*s for _,mu,s in c),max(mu+6*s for _,mu,s in c)
def equal(c,n):
    a,b=span(c);best=min((risk(c,np.linspace(a,b,k+1),n),k) for k in np.unique(np.geomspace(3,20000,500).astype(int)));return best
def kog(c,n,edges=False):
    a,b=span(c);x=grid(c);x=x[(x>=a)&(x<=b)];f,d=ff(c,x);T=np.concatenate([[0],np.cumsum(np.diff(x)*((d*d/f)**(1/3))[1:])]);T/=T[-1]
    r=[]
    for k in np.unique(np.geomspace(3,20000,400).astype(int)):
        e=np.interp(np.linspace(0,1,k+1),T,x);e[0],e[-1]=a,b;r.append((risk(c,e,n),k))
    return min(r)
def student(v):
    "R^(1/3)/J of Student's t with v degrees of freedom, exact"
    c=G((v+1)/2)/(np.sqrt(v*np.pi)*G(v/2))
    I=lambda a,b:v**((a+1)/2)*beta((a+1)/2,b-(a+1)/2)  # int |x|^a (1+x^2/v)^(-b) dx
    return (c*c*((v+1)/v)**2*I(2,v+3))**(1/3)/((c*c*(v+1)/v)**(2/3)*I(2/3,(2*v+4)/3))
def lognormal(s):
    "R^(1/3)/J of the lognormal density with log-scale s, with y = log x"
    y=np.linspace(-10*s*max(1,s),10*s*max(1,s),400001);f=norm.pdf(y/s)/s*np.exp(-y);d=f*np.exp(-y)*abs(1+y/s**2);w=np.exp(y)
    return np.trapezoid(d*d*w,y)**(1/3)/np.trapezoid((f*d)**(2/3)*w,y)
NORMAL=(1/(4*np.pi**.5))**(1/3)/((2*np.pi)**(-2/3)*1.5**(5/6)*G(5/6))
def two_peaks(q,s):
    "two normal peaks far apart; one is s times as narrow and holds the share q. Exact"
    return NORMAL*((1-q)**2+q*q*s**3)**(1/3)/((1-q)**(4/3)+q**(4/3)*s)
def row(k):
    c=mw()[k];R,J=RJ(c);q=R**(1/3)/J;o=[f'{k:24s}{q:6.2f}{q**1.5:7.2f}']
    for n in (1000,10000,100000,10**6):
        E,K=equal(c,n),kog(c,n);o.append(f'{E[0]/K[0]:8.2f} ({E[1]}, {K[1]})')
    return ' '.join(o)
if __name__=='__main__':
    print('density, R^(1/3)/J, its power 3/2, then equal/free at n=1e3..1e6 (numbers of bins on the range)')
    with ProcessPoolExecutor(4) as p:
        for r in p.map(row,mw()): print(r)
    print('normal, exact',NORMAL);print('Student t',[(v,round(float(student(v)),3)) for v in (.25,.5,1,2,3,5,10,100)])
    print('lognormal',[(s,round(float(lognormal(s)),3)) for s in (.25,.5,1,1.5,2)])
    q=np.linspace(0,1,100001);print('two peaks: s, largest ratio, at share',[(s,round(float(two_peaks(q,s).max()),2),round(float(q[two_peaks(q,s).argmax()]),3)) for s in (3,10,30,100)])
