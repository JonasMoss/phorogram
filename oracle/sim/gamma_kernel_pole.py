"""The rate of gamma kernels at a pole. By an AI agent. No human has read this.

Gamma kernel with one parameter b, for the beta density with f ~ x^-beta at 0. Least mean loss on [0, 0.95] over b, by quadrature, so f is known and nothing is simulated.
Expected by scaling: n^-r with r = (1-2 beta)/(3/2-2 beta). One ordinary bandwidth has (1-2 beta)/(2-2 beta).
Exponents are shown as long as the best b is not the least one of the list."""
import numpy as np
from scipy.special import gammaln, betaln
from numpy.polynomial.legendre import leggauss
def nodes(a,b,N): 
    e=np.geomspace(a,b,N+1); g,w=leggauss(6); return ((e[:-1,None]+np.diff(e)[:,None]*(g+1)/2).ravel(),(np.diff(e)[:,None]*w/2).ravel())
ns=10.**np.arange(4,11)
for be in (.1,.25,.4):
    f=lambda x: np.exp(-be*np.log(x)+2*np.log1p(-np.minimum(x,1-1e-16))-betaln(1-be,3))*(x<1)
    x,wx=nodes(1e-18,3,170); best=np.full(len(ns),np.inf); B=np.geomspace(1e-8,.1,44); arg=np.zeros(len(ns))
    for b in B:
        t,wt=nodes(1e-22,1,900); ft=f(t)*wt; a=x/b+1; E=np.empty(len(x)); V=np.empty(len(x))
        for i in range(0,len(x),170):
            K=np.exp((a[i:i+170,None]-1)*np.log(t/b)-t/b-gammaln(a[i:i+170])[:,None])/b; E[i:i+170]=K@ft; V[i:i+170]=K**2@ft
        # narrow kernels at large x/b are not resolved by t nodes: use the normal limit there
        sd=np.sqrt(x*b); far=sd/x<.02; fx=f(x); V=np.where(far,fx/(2*np.sqrt(np.pi)*sd),V); E=np.where(far,fx*(1+0*x)+(f(x*1.01)-f(x*.99))/(.02*x)*b+ .5*sd**2*(f(x*1.01)-2*fx+f(x*.99))/(.01*x)**2,E)
        ok=x<.95; L=(wx*ok)@(E-fx)**2+((wx*ok)@V)/ns; arg[L<best]=b; best=np.minimum(best,L)
    print(be,'exponents',(-np.diff(np.log10(best)))[arg[1:]>2e-8].round(3),'expected',round((1-2*be)/(1.5-2*be),3),'ordinary',round((1-2*be)/(2-2*be),3))
