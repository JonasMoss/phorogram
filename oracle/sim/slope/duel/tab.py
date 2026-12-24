import csv,collections,math,statistics as st,sys
D=collections.defaultdict(dict)
ds="linear exponential normal laplace cosine wave kinks bimodal".split()
for d in ds:
  for n in(1000,10000,100000):
    for e in("csv","main"):
      for l in open(f"dat/{d}_{n}.{e}"):
        a=l.rstrip().rsplit(",",2);h=a[0].split(",",3);D[d,n,h[3]][int(h[2])]=(float(a[1]),int(a[2]))
ms=[];[ms.append(k[2]) for k in D if k[2] not in ms]
for n in(1000,10000,100000):
  print("n",n);print("%-26s"%""+" ".join(x[:9].rjust(11) for x in ds)+"   geo.mean  worst")
  for m in ms:
    r=[];s=""
    for d in ds:
      v=D[d,n,m];o=D[d,n,"oracle"]
      if not v:s+="           -";continue
      a=[v[i][0] for i in v];b=[o[i][0] for i in v];q=st.mean(a)/st.mean(b);z=[x-q*y for x,y in zip(a,b)];se=st.pstdev(z)/math.sqrt(len(z))/st.mean(b);r.append(q);s+=f" {q:5.2f}({se:.2f})"
    if r:print("%-26s"%m+s+f"   {math.exp(st.mean(map(math.log,r))):.2f}  {max(r):.2f}")
