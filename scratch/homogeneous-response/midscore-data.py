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
bridge=(p/'check-signed-bridge.py').read_text().replace("bounds = run_path(str(Path(__file__).with_name('check-bin-response.py')))","")
exec(bridge.split('cells = {b: list(bridge_cells')[0])
if __name__=='__main__':
    order=int(sys.argv[1]); grid=int(sys.argv[2])
    atoms=normal_grid(grid)
    print(len(atoms),len(drifts))
    for x,p in atoms:print(x/S,p/S)
    for b in drifts:
        cells=list(bridge_cells(b,order))
        print(float(b),len(cells))
        for low,prob,m,p,vm,vu,mu,sig in cells:
            print(float(low),prob/S,*((v.lo+v.hi)/(2*S) for v in [m,p,vm,vu,mu]),sig/S)
