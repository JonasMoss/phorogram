from pathlib import Path
p=Path('oracle/sim/constc/chord.py')
s=p.read_text().replace("a = one/2\nh = (4*a/3)**3","h = one/3\na = arb(9).root(3)/4  # h = (4a/3)^3")
s=s.replace('    assert main.is_finite()', '''    assert main.is_finite()
    assert arb("0.65453640") < main.real < arb("0.65453642")''').replace('assert 0 < K < arb("1.65712")','assert 0 < K < arb(53)/32').replace('assert C > arb("0.125759")','assert C > arb("0.125781")')
p.write_text(s)
p=Path('oracle/notes/brownian-constant.md')
s=p.read_text().replace('0.125759>1/8',r'0.125781>1/8').replace('K_*<1.65712','K_*<53/32').replace(r'Take $a=1/2$ and $h=(4a/3)^3=8/27$.',r'Take $h=1/3$ and $a=9^{1/3}/4$, so $h=(4a/3)^3$.').replace(r'(0.67329351,0.67329353)',r'(0.65453640,0.65453642)').replace(r'and hence $C>0.125759$.',r'and hence $C^3>27/13568$.')
s=s.replace('test time 1 on the increasing side','test time 1 on the side favored by the slope').replace(r'\mathbf1_',r'\mathbf{1}_')
p.write_text(s)

