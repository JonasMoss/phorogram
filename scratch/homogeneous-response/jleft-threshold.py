exec(open('/workspace/jleft-check.py').read().split("for x in ['1.16'")[0])
iso=run_path('/workspace/phorogram/oracle/sim/homogeneous/check-isotonic.py')
for d in [1.17,1.175,1.18,1.19]:
 a,b=Q(str(d))-Q('.001'),Q(str(d))
 D=directed(a)
 for target in [.8255,.826]:
  req=[]
  for k in map(Q,['3.05','3.1','3.15','3.2','3.25']):
   for c in map(Q,['.15','.2','.25']):
    low=iso['lower'](a,b,0,k,c)+D-area['spacing'](a)
    z=(target-low)*b/(1+a*a/(k+c))
    req.append((float(z),float(k),float(c)))
  print(d,target,float(D),min(req),flush=True)
