from pathlib import Path
s=Path('/workspace/zero-projection.py').read_text()
b=Path('/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py').read_text()
b=b.replace('actions = make_actions()', 'actions = []').replace('    margin = bellman_bound(actions, t, I(p), I(target))','    margin = 1').replace("check_wide()\n","") if False else b[:b.rindex('check_wide()')].replace('actions = make_actions()', 'actions = []').replace('    margin = bellman_bound(actions, t, I(p), I(target))','    margin = 1')
b=b[:b.index("# Floor. Bound")]+b[b.index("# A window of length one"):b.index("def normal_grid")]+"\npl=Q('3.14159265358979323846'); S=I.S; ph=pl+Q('1e-20')\n"+b[b.index("# Bin-response §6."):]
b=b.replace("half_normal =","from functools import lru_cache\nhalf_normal =").replace('class I:',"from functools import lru_cache\npl=Q('3.14159265358979323846'); ph=pl+Q('1e-20')\nclass I:")
s=s.replace('bounds = run_path(str(Path(__file__).with_name("check-bin-response.py")))','bounds={}\nexec(b,bounds)')
exec(s)
