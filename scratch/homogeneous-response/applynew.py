from pathlib import Path
import ast
p=Path("oracle/sim/homogeneous/check-signed-bridge.py")
src=p.read_text()
i=src.index('    # Zero-price competitor for')
j=src.index('    # More time information')
src=src[:i]+src[j:]
txt="""# Two further scores for the isotonic comparison and uniform bound.
extra_tests = [
"""
for d,alpha,theta,name in [('1.14','2.378','.84','mids1.14'),('1.585','2.736','.805','midb1.585')]:
 data=ast.literal_eval(Path('/workspace/'+name).read_text().strip().splitlines()[-1])
 data=[x-100*max(i-71,0)**2 for i,x in enumerate(data)]
 txt+=f"    ('{d}', '{alpha}', '{theta}', [\n"
 for i in range(0,81,7):
    txt+='        '+', '.join(map(str,data[i:i+7]))+',\n'
 txt+='    ]),\n'
txt+= """]


def extra_scores(cells):
    for width, alpha, theta, data in extra_tests:
        assert min(certify(cells,Q(width),Q(alpha),0,data,6,Q(theta))) > 0


"""
src=src.replace('if __name__ == "__main__":',txt+'if __name__ == "__main__":')
src=src.replace("    saving = run_path(", "    extra_scores(cells)\n    saving = run_path(")
p.write_text(src)
p=Path('oracle/sim/homogeneous/check-dilation.py')
s=p.read_text().replace('''# Uniform bounds at each price threshold. The same d is used for the
# small-floor bridge and the wide-floor triangular response.''','''# The first row combines check-signed-bridge.py and check-lag.py.
# For the remaining prices use the triangular response below.''')
s=s.replace('".5633"', '".5752"').replace('Q("1.31")','Q("1.339")')
s=s.replace('''for row in [
    ("1.645","0",    ".5752", ".77",  "1.216", ".92"),''','''d = Q("1.585")
assert 1/d < 3*(Q("1.96394")-Q(".5752"))/Q("3.18")
assert 3*d*Q(".5752") < Q("2.736")
for row in [''')
i=s.index('    if p == 0:')
j=s.index('    assert 0 < a <= 1',i)
s=s[:i]+'''    bridge(d, p, 3*d*(risk-p*density))

'''+s[j:]
p.write_text(s)
