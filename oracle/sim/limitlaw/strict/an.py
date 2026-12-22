import sys,numpy as np
a=np.loadtxt(sys.argv[1]);Bs=[b for b in dict.fromkeys(a[:,1])]
k=a[a[:,1]==0]
print("kappa: bins,cross,rho.05,.1,.2:",k[:,3:8].mean(0),k[:,3:8].std(0)/len(k)**.5,"EX",k[:,8].mean(), "max h",a[:,9].max())
for b in Bs:
  if b==0: continue
  x=a[a[:,1]==b];n=min(len(x),len(k))
  r=(x[:n,3:8]-k[:n,3:8]);mm=k[:,3:8].mean(0);
  print(b,"ratio-1:",np.round(r.mean(0)/mm,4),"se",np.round(r.std(0)/n**.5/mm,4),"EX",x[:,8].mean().round(4),x[:,8].std()/len(x)**.5)
