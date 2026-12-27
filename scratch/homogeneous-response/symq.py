exec(open('/workspace/qgp.py').read().split("if __name__==")[0])
def symdata(n):
 x=np.arange(-n-3,n+3,.004)+.002
 H=-np.sign(x)*np.maximum(0,np.minimum(np.abs(x),1-np.abs(x)))**2/2
 v=np.array([Z(x-i-j,k) for j,k in [(.5,0),(1,0),(1,1),(.5,1)] for i in range(-n,n)]+[H])*sqrt(.004)
 return v@v.T
def symmake(K,a):
 N=len(a)
 p=np.cumsum(np.eye(N)[N//2-1]*.5+np.eye(N)[N//2]*.5-a)
 D=np.zeros_like(K); R=np.zeros_like(K)
 for i in range(N):
  D[i,i]=a[i];D[N+i,2*N+i]=D[2*N+i,N+i]=-p[i]
  R[i,3*N+i]=R[3*N+i,i]=a[i]
 Q=D@K
 return sqrt(np.trace(R@K@R@K)*2/12),Q,K
for n in [4,6,8,10,12,16,20]:
 K=symdata(n)
 a=np.exp(-abs(np.arange(-n,n)+.5)*.07);a/=sum(a)
 T=symmake(K,a)
 for k in [.35,.38,.41]:
  check(T,2.61,k,.97,True)
