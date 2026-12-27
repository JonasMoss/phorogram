from pathlib import Path
s=Path('/workspace/phorogram/oracle/sim/homogeneous/check-wide-projection.py').read_text()
b=Path('/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py').read_text()
b=b.replace('actions = make_actions()', 'actions = []').replace('    margin = bellman_bound(actions, t, I(p), I(target))','    margin = 1').replace("check_wide()\n","") if False else b[:b.rindex('check_wide()')].replace('actions = make_actions()', 'actions = []').replace('    margin = bellman_bound(actions, t, I(p), I(target))','    margin = 1')
b=b[:b.index("# Floor. Bound")]+b[b.index("# A window of length one"):b.index("def normal_grid")]+"\npl=Q('3.14159265358979323846'); S=I.S; ph=pl+Q('1e-20')\n"+b[b.index("# Bin-response §6."):]
b=b.replace("half_normal =","from functools import lru_cache\nhalf_normal =").replace('class I:',"from functools import lru_cache\npl=Q('3.14159265358979323846'); ph=pl+Q('1e-20')\nclass I:")
s=s.replace('bounds = run_path(str(Path(__file__).with_name("check-bin-response.py")))','bounds={}\nexec(b,bounds)')
s=s.replace('return D, sigma2.sqrt(), I(Q(frob, 4*S**6)).sqrt()',"""rem = (sigma2-(D-I(".3039"))*(D-I(".3039")))/(D-6*odd)
    print('projs',[(x.lo/S,x.hi/S) for x in (odd,D,sigma2.sqrt(),rem)])
    return D, sigma2.sqrt(), I(Q(frob, 4*S**6)).sqrt()""")
s=s.replace('c0 = (row+mult*l).hi','c0 = (row+mult*l-I(".029")*l*l/(rate*rate)).hi').replace('I(D.lo, D.lo)/(4*rate*rate)','(I(D.lo,D.lo)+I(".029"))/(4*rate*rate)').replace('rate, end = 32','rate, end = 48')
s=s.replace('("2.546", ".8256", ".01351", ".00200")','("2.544", ".8255", ".014", ".0025")').replace('("2.55", ".8270", ".01326", ".00194")','("2.543", ".8255", ".014", ".0025")').replace('("2.56", ".8304", ".01267", ".00182")','("2.542", ".8255", ".014", ".0025")')
s=s.replace("        assert risk.lo > I(target).hi","")
exec(s)
