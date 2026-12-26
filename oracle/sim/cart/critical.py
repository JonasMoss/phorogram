# M=1, pure noise: Gamma_{d+1}=(Z^2-lam+G1+G2)^+; stable iteration (mass at 0 fixed as the remainder), escape = mass beyond grid
import numpy as np
from scipy.stats import chi2
from scipy.signal import oaconvolve
d=.05
def run(lam,n,it=1500):
    x=np.arange(n)*d;k=round(lam/d); z=np.diff(chi2.cdf(np.r_[0,x+d/2],1)); g=np.zeros(n);g[0]=1;o=0
    for i in range(it):
        t=np.convolve(np.convolve(g,g)[:n],z)[:n]; a=np.zeros(n); a[1:n-k]=t[k+1:]; r=a.sum()
        if a[-k-200:].sum()>1e-3 or r>1: return i,'escapes'
        a[0]=1-r; m=(a*x).sum(); 
        if abs(m-o)<1e-9: return i,'fixed, mean %.4f P(0) %.4f'%(m,a[0])
        o=m;g=a
    return it,'mean',o
for lam in (3.7,3.8,3.9,4,4.1,4.2,4.4,4.8,5.4): print(lam,run(lam,1600),flush=True)
