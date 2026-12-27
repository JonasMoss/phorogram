from runpy import run_path
from fractions import Fraction as Q
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
 a=run_path('phorogram/oracle/sim/homogeneous/check-area.py')
for d in [1.12,1.13,1.14,1.15,1.16,1.18,1.20,1.3,1.5,1.6,1.9]:
 d=Q(str(d))
 print(float(d),float(a["spacing"](d)),float(a['excursion'](d)*2*d))
