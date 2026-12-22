import sys,numpy as np
a=np.loadtxt(sys.argv[1]);rs=sorted(set(a[:,1]));n=min((a[:,1]==r).sum() for r in rs)
D={r:a[a[:,1]==r][:n,3:8] for r in rs};k=D[1.0].mean(0);se=lambda x:x.std(0)/n**.5
print("n",n,"cols: bins,cross,rho.05,.1,.2; kappa",k,"maxh",a[:,9].max())
for r in rs: print(r,np.round(D[r].mean(0)/k,4),np.round(se(D[r]-D[1.0])/k,4))
a1=1/(8*np.pi**.5);a2=1/(2*np.pi)**.5
for h in sorted({round(1-r,3) for r in rs if r<1}):
  p,m=D.get(round(1+h,3)),D.get(round(1-h,3))
  if p is None or m is None: continue
  f1=(p-m)/(2*h)/k;f2=(p+m-2*D[1.0])/h**2/k
  A=-2/9*a1+f1*(4/3*a1-2/3*a2)+f2*(a1-a2)
  print("h",h,"f'/k",np.round(f1.mean(0),3),np.round(se(f1),3),"f''/k",np.round(f2.mean(0),2),np.round(se(f2),2),"A/k",np.round(A.mean(0),2),np.round(se(A),2))
