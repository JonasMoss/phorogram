# phi between the values of phi_fine.txt: cubic spline of log phi in log r, the exact form r+1/(12r^2) for r<0.1,
# and C+b r^(-1/2) for r>25, with C=0.2192 (notes/brownian-constant.md) and b fitted on r>8. limit(f, f', rho, lambda) is the integral R(lambda,rho) for values on a fine mesh.
import numpy as np, os
D=np.loadtxt(os.path.join(os.path.dirname(os.path.abspath(__file__)),'phi_fine.txt')); X,Y=np.log(D[:,0]),np.log(D[:,1]); h=np.diff(X); n=len(X)
A=np.eye(n); b=np.zeros(n)
for i in range(1,n-1): A[i,i-1:i+2]=h[i-1],2*(h[i-1]+h[i]),h[i]; b[i]=6*((Y[i+1]-Y[i])/h[i]-(Y[i]-Y[i-1])/h[i-1])
M=np.linalg.solve(A,b)
m=D[:,0]>8; w=1/D[m,2]; g=D[m,0]**-.5; tail=(.2192,np.sum(w*w*g*(D[m,1]-.2192))/np.sum((w*g)**2))
def phi(r):
    r=np.minimum(np.maximum(r,1e-9),1e12); x=np.log(np.clip(r,D[0,0],D[-1,0])); i=np.clip(np.searchsorted(X,x)-1,0,n-2); u=X[i+1]-x; v=x-X[i]
    y=np.exp((M[i]*u**3+M[i+1]*v**3)/(6*h[i])+(Y[i]/h[i]-M[i]*h[i]/6)*u+(Y[i+1]/h[i]-M[i+1]*h[i]/6)*v)
    return np.where(r<.1,r+1/(12*r*r),np.where(r>25,tail[0]+tail[1]*r**-.5,y))
def limit(f,fp,rho,lam): return np.mean((f*np.abs(fp))**(2/3)*phi(lam*rho*(f/np.maximum(fp**2,1e-30))**(1/3)))
