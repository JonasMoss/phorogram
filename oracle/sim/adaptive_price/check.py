from pathlib import Path
from math import isfinite
from subprocess import check_output
from collections import defaultdict

for filename, rows in [('paired.dat',80), ('samples.dat',40), ('nofloor.dat',8)]:
    lines=Path(filename).read_text().splitlines()
    names=lines[0].split()
    assert len(lines)==rows+1
    groups=defaultdict(list)
    for line in lines[1:]:
        assert len(line.split())==len(names)
        r=dict(zip(names,line.split()))
        v={k:float(x) for k,x in r.items() if k!='rule'}
        assert all(isfinite(x) for x in v.values())
        assert all(v[k]>=0 for k in v if k.startswith('se'))
        diff=v['cart']-v['global'] if 'cart' in v else v['noFloor']-v['limited']
        assert abs(diff-v['difference'])<2e-7
        if 'advantage' in v:
            assert v['advantage']>=0
            groups[v['seed']].append(v)
    for group in groups.values():
        for a,b in zip(group,group[1:]):
            assert a['price']<b['price']
            for k in ['leavesG','leavesC']: assert a[k]>=b[k]
    print(filename,rows,'rows checked')

# Duplicate the same cut to remove the difference between the two recursions.
out=check_output(['/tmp/compare_price','8','.5','1000','515','.4','.4'],text=True)
for line in out.splitlines():
    r=list(map(float,line.split()))
    assert r[11:15]==[0,0,0,0] and r[15]==r[17]
# Root cannot be split. Expected cost per length is h^2/12+1/h.
out=check_output(['/tmp/compare_price','2','1.1','20','73','.25','.4'],text=True)
for line in out.splitlines():
    r=list(map(float,line.split()))
    assert abs(r[7]-5/6)<1e-7 and r[9]==r[7]
print('Single-fraction and forced-root checks passed')
