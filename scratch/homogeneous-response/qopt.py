exec(open('/workspace/qgp.py').read().split("if __name__==")[0])
for n in [3,4,5,6,8,10,12,15,18,22]:
 K=data(n)
 for d in [2.61,2.615]:
  def f(p):
   beta,k,x,s=p
   a= np.exp(-abs(np.arange(-n,n+1))*x); a/=a.sum()
   v,Q,K1=make(K,a)
   t=d**1.5
   def price(y):
    c=min(y,.5)
    return 2*beta/(3*(1+y))-k/(1-k)*t*t*(3/16)*(c-4*c**3/3)**2/y
   D=t*t/6-4/3*beta+min(0,so.minimize_scalar(price,bounds=(.02,1),method='bounded').fun)
   f0=t*t/12+2/3*beta*(2-beta)+k*beta**2*(K[0,0]-v)-d*.83
   C=np.eye(len(Q))-2*s*k*beta**2*Q
   r=np.linalg.det(C)
   if r<0:return 100
   V=(K@np.linalg.inv(C))[-1,-1]*4*t*t*beta**2
   pen= exp(-D*s+V*s*s/2)/sqrt(r)/s/exp(1)
   return pen-f0
  res=so.minimize(f,[.95,.4,.15,3.0],bounds=[(.8,1.1),(.25,.7),(0,1),(1,4)])
  print(d,n,res.x,-res.fun)
