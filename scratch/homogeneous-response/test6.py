exec(open('/workspace/eff.py').read().split("if __name__=='__main__'")[0])
for n in [20,22,24]:
 K=symdata(n);K[4*n:8*n]*=-1;K[:,4*n:8*n]*=-1
 a=(n+.5-abs(np.arange(-n,n)+.5));a/=sum(a)
 v,Q,K=symmake(K,a)
 k,beta,s=5/14,.975,3.8
 d=2.61;t=d**1.5
 A=2*s*k*beta**2*Q
 print('n',n,'v',v,'t^2/6-4β/3',t*t/6-4*beta/3)
 f0=t*t/12+2/3*beta*(2-beta)+k*beta**2*(K[0,0]-v)-d*.83
 def price(x):return 2*beta/(3*(1+x))-k/(1-k)*t*t*(3/16)*(x-4*x**3/3)**2/x
 print('f0',f0,so.minimize_scalar(price,bounds=(.001,.5),method='bounded').fun)
 print('A',np.max(abs(np.linalg.eigvals(A))))
 P=np.eye(len(Q))
 tot=0
 for i in range(13):
  tr=np.trace(P); lin=K[-1]@P[:,-1]*(2*t*beta*s)**2
  tot+=((tr/i if i else 0)+lin)/2
  print(i,round(tr,7),round(lin,8),round(tot,8),exp(tot-s*(t*t/6-4*beta/3)-1)/s)
  P=P@A
