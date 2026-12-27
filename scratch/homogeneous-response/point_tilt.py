from fractions import Fraction as Q
p='/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py'
exec(open(p).read().split('# Homogeneous-gap §10. Test')[0])
for d in map(Q,['2.546','1.2','1.3','1.4','1.5','1.6','1.7','1.8','1.9','2.0','2.1','2.2','2.3','2.4','2.5','1.09','.90','.80','.70']):
 lo,hi=0,250
 while hi>lo+1:
    m=(lo+hi)//2
    p=Q(m,100)
    target=3*d*(Q('.8255')-Q('.352')*p)
    margin=bellman_bound(actions,I(d**3).sqrt(),I(p),I(target))
    if margin>0:
      hi=m
      last=margin
    else: lo=m
 print('done',float(d),hi/100,float(last), flush=True)
