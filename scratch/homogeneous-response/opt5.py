exec(open('/workspace/eff.py').read().split("if __name__=='__main__'")[0])
for n in [14,16,18,20,22,24]:
 K=symdata(n);K[4*n:8*n]*=-1;K[:,4*n:8*n]*=-1
 for r in [1,2]:
  a=(n+.5-abs(np.arange(-n,n)+.5))**r;a/=sum(a)
  T=symmake(K,a)
  def fun(y):
   k,beta,s=y
   v,Q,K=T; d=2.61; t=d**1.5
   def p(x):
    c=min(x,.5)
    return 2*beta/(3*(1+x))-k/(1-k)*t*t*(3/16)*(c-4*c**3/3)**2/x
   D=t*t/6-4/3*beta+min(0,so.minimize_scalar(p,bounds=(.02,.5),method='bounded').fun)
   f0=t*t/12+2/3*beta*(2-beta)+k*beta**2*(K[0,0]-v)-d*.83
   Q1=k*beta**2*Q;C=np.eye(len(Q))-2*s*Q1
   w=np.linalg.det(C)
   if w<0:return 100
   v0=4*t*t*beta**2*K[-1,:]@np.linalg.solve(C,np.eye(len(Q))[-1,:])
   return exp(-s*D+s*s*v0/2)/sqrt(w)/exp(1)/s-f0
  R=so.minimize(fun,[.37,.97,3.6],method='Nelder-Mead')
  print(n,r,R.x,-R.fun, -fun([.358,.975,3.8]))
