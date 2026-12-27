from pathlib import Path
from ast import literal_eval
src=Path('/workspace/zsigned.py').read_text()
src=src.replace('order = 4\n','').replace('def tails(b, x):','def tails(b, x, order):').replace('def bridge_cells(b):','def bridge_cells(b, order):').replace('list(tails(b, abs(b)))','list(tails(b, abs(b), order))').replace('list(tails(b, x+Q(1, 6)))','list(tails(b, x+Q(1, 6), order))').replace('list(bridge_cells(b))','list(bridge_cells(b, 4))')
src=src.replace('    ga = za = normal_grid(grid)','    assert 0 < c <= 1\n    ga = za = normal_grid(grid)')
src=src.replace('    for i, coeff in enumerate(sums):','    for i, coeff in enumerate(sums):').replace('        if a <= 0:', '        # A concave quadratic attains its minimum at an endpoint.\n        if a <= 0:')
src+= """

# More time information and a larger quadratic term at price zero.
# These tables have the same scale and state grid as above.
zero_tests = [
"""
for width,alpha,name in [('1.12','2.3664','ztest3'), ('1.125','2.3697','zs1125')]:
    data=literal_eval(Path('/workspace/'+name).read_text().strip().splitlines()[-1])
    data=[x-100*max(i-71,0)**2 for i,x in enumerate(data)]
    src+="    ('"+width+"', '"+alpha+"', [\n"
    for i in range(0,len(data),7):src+='        '+', '.join(map(str,data[i:i+7]))+',\n'
    src+='    ]),\n'
src+="""] 
cells = {b: list(bridge_cells(b, 8)) for b in drifts}
scores = {}
for d, alpha, data in zero_tests:
    d, alpha = Q(d), Q(alpha)
    assert min(certify(cells,d,alpha,0,data,6,Q('.87'))) > 0
    scores[d] = alpha

saving = run_path(str(Path(__file__).with_name('check-area.py')))['saving']
risk = Q('.826')
assert risk**3 > Q(27,48)
# The fourth old bridge row now gives the stronger risk on [1.08,1.09].
assert Q(tests[3][2])/Q('1.09') - Q('1.329') + saving(Q('1.08'), Q('1.09')) > risk
# Integrate (d P)' <= 3 K / 2 backwards from the certified score.
d = Q('1.12')
K = 0
for i in range(111,108,-1):
    a, b = Q(i,100), Q(i+1,100)
    K = max(K, Q('1.329')-saving(a,b))
    for x in (a,b):
        assert scores[d]-3*K*(d-x)/2 > x*(risk+K)

# At a low-risk point the scaled area bound forces a negative derivative.
a, b, u = d, Q('1.125'), Q('1.05')
k = 2-2/u**3
cost = u*(Q('1.329')-saving(a/u**2,b/u**2))
assert scores[b]/b > (1-k/3)*risk+cost+k*Q('.004')/3
print('Zero price: risk above .826 through 1.12, slope test through 1.125')
""".replace('] \n',']\n')
Path('oracle/sim/homogeneous/check-signed-bridge.py').write_text(src)
