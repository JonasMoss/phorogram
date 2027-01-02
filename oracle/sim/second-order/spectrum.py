"""Predicts the excess of pilots in the local model from the response chi(w) to a slope error of frequency w (rows O: of output.txt).
Columns: window k, moving line, Epanechnikov kernel, and the two simple laws 12 chi(0)/k^3 and 2 chi_B/k^2."""
import numpy as np
w=np.array([.1,.25,.5,1,2,4,8]); chi=np.array([2.55,2.38,1.70,.806,.244,.044,.008])
g=np.linspace(0.001,60,600000); X=np.exp(np.interp(np.log(g),np.log(w),np.log(chi),left=np.log(2.6)))
X=np.where(g>8,.008*(8/g)**2.46,X)
d=g[1]-g[0]
print('chiB',X.sum()*d/np.pi)
for k in (4,8,16,32):
    a=g*k/2
    box=np.sin(a)/a; ep=3*(np.sin(a)-a*np.cos(a))/a**3
    print(k,(X*g**2*box**2).sum()*d/np.pi,(X*g**2*ep**2).sum()*d/np.pi, 2.6*12/k**3, 1.62/k**2)
