"""Pool the runs. Value on mesh 1024 = pooled value on mesh 64 + pooled paired difference.
The error of the difference in nested.csv is taken from the variance in paired.csv."""
import csv,math,os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
def rd(f):return {(int(r[0]),float(r[3]),r[4],int(r[5])):list(map(float,r[6:])) for r in list(csv.reader(open(f)))[1:]}
a,b,c,e=rd('mesh64.csv'),rd('nested.csv'),rd('price.csv'),rd('paired.csv')
N1,N2=16018,22791
A=lambda p,q:(math.hypot(p[0],q[0]),math.hypot(p[0],q[0])+math.sqrt(5.9915)*max(p[1],q[1]))
for t in('total','bias','noise','count'):
  for k in(1,2,3):
    o=[]
    for i in(0,2):
        w=[(x[64,0,t,k][i],x[64,0,t,k][i+1]) for x in(a,b,c,e)]
        W=sum(1/s**2 for _,s in w);m=sum(v/s**2 for v,s in w)/W;s=W**-.5
        d1,s1=e[1024,0,t,k][4+i:6+i];d2=b[1024,0,t,k][i]-b[64,0,t,k][i]
        d=(N1*d2+N2*d1)/(N1+N2);sd=s1*math.sqrt(N2/(N1+N2))
        o+=[(m,s),(m+d,math.hypot(s,sd))]
    print(t,k,'m64 (%.1f±%.1f, %.1f±%.1f)'%(*o[0],*o[2]),'amp %.1f upper95 %.1f'%A(o[0],o[2]),'m1024 (%.1f±%.1f, %.1f±%.1f)'%(*o[1],*o[3]),'amp %.1f upper95 %.1f'%A(o[1],o[3]))
