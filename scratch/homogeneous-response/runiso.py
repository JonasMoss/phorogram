from runpy import run_path
from fractions import Fraction as Q
a=run_path('oracle/sim/homogeneous/check-isotonic.py')
for i in range(112,116):
 d=Q(i,100)
 for j in range(2):
    l=d+Q(j,200)
    b=l+Q(1,200)
    K=Q('1.329')-Q('.0422')
    p=(Q('2.407')-3*K*(Q('1.16')-b)/2)/b
    print(float(l),float(p),*(round(float(a['lower'](l,b,p,Q(str(k)),Q('.2'))),6)for k in [3,3.1,3.2]))
