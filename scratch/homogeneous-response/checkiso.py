from runpy import run_path
from fractions import Fraction as Q
a=run_path('oracle/sim/homogeneous/check-isotonic.py')
for i in range(108,117):
 d=Q(i,100)
 print(float(d),[round(float(x),7) for x in a['costs'](d,d,Q('3.1'),Q('.2'))], flush=True)
for i,score in [(112,'2.3664'),(114,'2.378'),(115,'2.384'),(116,'2.407')]:
 d=Q(i,100)
 for cap in [0,Q('.2')]:
  print(i,cap,*[round(float(a['lower'](d-s,d,Q(score)/d,cap=cap)),6) for s in (Q('.02'), Q('.01'), Q('.005'),0)])
