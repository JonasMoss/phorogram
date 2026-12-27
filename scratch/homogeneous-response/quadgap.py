import numpy as np
from math import *
def Z(x,der=0):
 y=x[:,None] - np.array([-1.5,-.5,.5,1.5])
 # tent cubic convolution via distributional derivative of y on [-1/2,1/2].
 o=(np.maximum(0,y)**(3-der)@np.array([1,-3,3,-1]))/factorial(3-der)
 o-=.5*(np.maximum(0,y)**(2-der)@np.array([1,-1,-1,1]))/factorial(2-der)
 return o*sqrt(12)*(abs(x)<1.5)
def mat(n):
 x=np.arange(-n-2,n+2,.002)+.001
 v=np.array([Z(x-i-j,k) for j,k in [(0,0),(.5,0),(.5,1),(0,1)] for i in range(-n,n+1)])*sqrt(.002)
 return v@v.T
def calc(a):
 N=len(a)
 p=np.cumsum(np.eye(N)[N//2]-a)
 K=mat(N//2)
 D=np.zeros_like(K);R=np.zeros_like(K)
 for i in range(N):
  D[i,i]=a[i];D[N+i,2*N+i]=D[2*N+i,N+i]=-p[i]
  R[i,3*N+i]=R[3*N+i,i]=a[i]
 Q=D@K
 return sqrt(np.trace(R@K@R@K)*2/12),np.trace(Q),sqrt(2*np.trace(Q@Q)),np.linalg.eigvals(Q).real.max(),np.linalg.eigvals(Q).real.min()
if __name__=='__main__':
 print(mat(1)[:3,:3],mat(1)[9:,9:])
 for n in range(1,10):
  print(n,calc(np.ones(2*n+1)/(2*n+1)))
