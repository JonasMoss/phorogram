from runpy import run_path
from fractions import Fraction as Q
globals().update({k:v for k,v in run_path('/workspace/phorogram/oracle/sim/homogeneous/check-isotonic.py').items() if k in ['costs','lower']})
score=Q("2.407")/Q("1.16")
for i in range(1120,1160,5):
 a=Q(i,1000)
 b=Q(i+5,1000)
 row = max((lower(a,b,score,Q(k,10),Q(h,10)),k,h) for k in range(28,35) for h in range(0,6))
 print(float(a),float(row[0]),row[1:],tuple(map(float,costs(a,b,Q(row[1],10),Q(row[2],10)))))
