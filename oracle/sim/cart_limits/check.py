"""Check the saved runs and exercise both recursions on short trees."""
from pathlib import Path
import math
import subprocess
import tempfile

base = Path(__file__).resolve().parent

def rows(name):
    header, *data = (base / name).read_text().splitlines()
    return [dict(zip(header.split(), map(float, line.split()), strict=True))
            for line in data]

mirror = rows('mirror.dat')
continuous = rows('continuous.dat')
assert len(mirror) == len({(r['length'], r['delta'], r['price']) for r in mirror}) == 40
assert len(continuous) == len({(r['n'], r['delta']) for r in continuous}) == 12
for r in continuous:
    assert 0 < r['oracle'] <= r['stop'] and 1 <= r['oracleBins'] <= r['n']**(1/3)/r['delta']
    assert min(r['seO'], r['seS'], r['seBins']) > 0
for r in mirror:
    assert r['risk'] > 0 and r['se'] > 0
paired = {r['price']:r for r in rows('../adaptive_price/paired.dat')
          if (r['p'],r['q'],r['L'],r['floor']) == (.4,.6,24,1)}
z = []
for r in mirror:
    if r['length'] == 24 and r['delta'] == 1:
        old = paired[r['price']]
        z.append(abs(r['risk']-old['cart'])/math.hypot(old['seC'], r['se']))
assert len(z) == 4 and max(z) < 4
print('Maximum discrepancy in combined standard errors', max(z))

with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp)/'test'
    def build(source):
        subprocess.run(['g++','-std=c++17',source,'-o',exe], check=True)
    build(base/'mirror.cpp')
    out = subprocess.check_output([exe,'.4','2','1','10','11'],text=True)
    for line in out.splitlines():
        assert abs(float(line.split()[-2])-(.5+4/12)) < 1e-6
    test = Path(tmp)/'test.cpp'
    test.write_text('#define main simulation_main\n#include "'+str(base/'continuous.cpp')+'''"
#undef main
int main(){
    n=8; X={.1,.2,.3,.55,.6,.7,.8,.9}; stopLength=1;
    w=.51;
    Fit a=tree(0,1,0,n);
    assert(a.bins==1 && fabs(a.oracle-1./12)<1e-12);
    w=.5;
    Fit b=tree(0,1,0,n);
    assert(b.bins==2 && fabs(b.oracle-1./48)<1e-12 && fabs(b.stop-a.oracle)<1e-12);
}
''')
    build(test)
    subprocess.run([exe],check=True)
print('Short tree checks passed')
