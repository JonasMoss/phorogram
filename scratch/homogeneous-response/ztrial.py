from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
import sys
p=Path('/workspace/phorogram/oracle/sim/homogeneous')
bins=(p/'check-bin-response.py').read_text()
pl=Q('3.141592653589793238462643383279502884197169399375105820974944')
ph=pl+Q(1,10**60)
exec(('class I:'+bins.split('class I:')[1].split('def bridge_tails')[0]).replace('10**22','10**42'))
bounds=globals().copy()
bridge=Path('/workspace/zsigned.py').read_text().replace("bounds = run_path(str(Path(__file__).with_name('check-bin-response.py')))","")
exec(bridge.split('cells = {b: list(bridge_cells')[0])
import ast
order=8
data=ast.literal_eval(Path('ztest3').read_text().strip().splitlines()[-1])
cells = {b: list(bridge_cells(b)) for b in drifts}
print('cells',sum(map(len,cells.values())),flush=True)
m=certify(cells,Q('1.12'),Q('2.3657'),0,data,6,Q('.87'))
print([(k,round(float(v),5)) for k,v in enumerate(m) if v<=Q('.002')])
