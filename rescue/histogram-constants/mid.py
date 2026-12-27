import numpy as np
val=0
for r in (16,32,64,128):
 y=np.loadtxt('a%d.csv'%r,delimiter=',',skiprows=1,max_rows=None)
 a,b=[z[z[:,0].argsort(),4:] for z in (y[y[:,3]==r//2],y[y[:,3]==r])]
 _,i,j=np.intersect1d(y[y[:,3]==r//2,0],y[y[:,3]==r,0],return_indices=True)
 a,b=y[y[:,3]==r//2][i,4:],y[y[:,3]==r][j,4:]
 for z in (b,b-a):
  print(r,z.mean(0)[:4],z.std(0)[:4]/len(z)**.5)
 if r==16:val=np.array([.4311562-.0773729-.047172-.0296646,0,0,0])+a.mean(0)[:4]
 val=val+(b-a).mean(0)[:4]
 print(val,val[2]*1.16519432)
