# asymptotic share rho of the hindsight gain for lag criteria C = T0 - 2 sum_{l=1}^K b_l T_l (+const/(nh)), 2 sum b=1, 12 sum l^2 b_l = alpha
import numpy as np
from scipy.optimize import minimize
def rho(b): return (1+(np.diff(np.r_[b,0])**2).sum()/(1+b[0])**2)**-.5
def best(K,alpha=None):
    l=np.arange(1,K+1.); A=[np.ones(K)]; c=[.5]
    if alpha: A.append(l*l); c.append(alpha/12)
    A=np.array(A); x0=np.linalg.lstsq(A,np.array(c),rcond=None)[0]; N=np.linalg.svd(A)[2][len(c):]
    if len(N)==0: return x0
    r=minimize(lambda z:-rho(x0+z@N),np.zeros(len(N)),tol=1e-14); return x0+r.x@N
if __name__=="__main__":
    np.set_printoptions(precision=4,suppress=True)
    for K in(1,2,3,4,6,8): b=best(K); print("free",K,rho(b),"alpha=%.1f"%(12*(np.arange(1,K+1)**2*b).sum()),b)
    for al in(1,2,3):
        for K in(2,3,4,6,8,12): b=best(K,al); print("alpha",al,K,"%.4f"%rho(b),b)
