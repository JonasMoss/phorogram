from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
import sys
p=Path('/workspace/phorogram/oracle/sim/homogeneous')
bins=(p/'check-bin-response.py').read_text()
pl=Q("3.141592653589793238")
ph=pl+Q(1,10**18)
exec(('class I:'+bins.split('class I:')[1].split('def bridge_tails')[0]).replace('10**22','10**22'))
bounds=globals().copy()
bridge=Path('/workspace/zsigned.py').read_text().replace("bounds = run_path(str(Path(__file__).with_name('check-bin-response.py')))","")
exec(bridge.split('cells = {b: list(bridge_cells')[0])
import ast
order=8
data=ast.literal_eval(Path('midb1.585').read_text().strip().splitlines()[-1])
data=[x-100*max(i-71,0)**2 for i,x in enumerate(data)]
cells = {b: list(bridge_cells(b)) for b in drifts}
print('cells',sum(map(len,cells.values())),flush=True)
m=certify(cells,Q('1.585'),Q('2.736'),0,data,6,Q('.805'))
print([(k,round(float(v),5)) for k,v in enumerate(m) if v<=Q('.002')])
