from pathlib import Path
from ast import literal_eval
src=Path("check-signed.py").read_text().replace("from bridge_normal import I, gauss_tail, normal_grid","from pathlib import Path\nfrom runpy import run_path")
src=src.replace("S = I.S", """bounds = run_path(str(Path(__file__).with_name('check-bin-response.py')))
I = bounds['I']
gauss_tail = bounds['gauss_tail']
normal_grid = bounds['normal_grid']
S = I.S""").replace("ga = normal_grid(4)\nza = normal_grid(4)\n","")
src=src.replace("def continuation(q, sigma, w, slopes):","def continuation(q, sigma, w, slopes, ga):")
src=src.replace("alpha, w, slopes):","alpha, w, slopes, ga):").replace("sigma, w, slopes)","sigma, w, slopes, ga)").replace(" S, w, slopes)"," S, w, slopes, ga)").replace(" 0, w, slopes)"," 0, w, slopes, ga)").replace("alpha, w, slopes))","alpha, w, slopes, ga))")
src=src.replace("price, data):","price, data, grid):\n    ga = za = normal_grid(grid)")
src=src.replace("return I(a//S**2-20*(1+q.hi-q.lo), a//S**2), I(b//S, -(-b//S))","value = a//S**2-20*(1+q.hi-q.lo)\n    return I(value, value), I(b//S, -(-b//S))")
src+= """


# Candidate potentials in millionths at multiples of 1/8 from -5 to 5.
# The last two segments continue linearly to infinity. Only the exact
# inequalities verified above matter, not how these test values were chosen.
tests = [
"""
for i,(d,price,alpha,floor,u,r,grid) in enumerate([('1.02','.30','2.046','.95','1.058','.83',4),('1.05','.14','2.19','1.02','1.027','.83',4),('1.08','.01','2.3136','1.05','1.002','.83',4),('1.09','0','2.331','1.08','1','.8257',6)]):
    vals=literal_eval(Path("price.txt" if i<2 else "mom4.txt").read_text().splitlines()[[2,0,0,2][i]])
    src+='    ('+', '.join(repr(x) for x in [d,price,alpha,floor,u,r,grid])+', [\n'
    for j in range(0,len(vals),7):
        src+='        '+', '.join(map(str,vals[j:j+7]))+',\n'
    src+='    ]),\n'
src+="""]
cells = {b: list(bridge_cells(b)) for b in drifts}
for d, p, alpha, start, u, risk, grid, data in tests:
    d, p, alpha, start, u, risk = map(Q, (d, p, alpha, start, u, risk))
    assert 1 <= u and d >= start and p >= 0 and risk**3 > Q(27,48)
    saving = bounds['spacing'](start/u**2)
    assert alpha+p/2 > d*(risk+Q('1.329')-saving)
    assert (risk+Q('1.329')*u-alpha/d-saving)**3 < Q(9,16)*(2-2/u**3)*p*p
    assert min(certify(cells,d,alpha,p,data,grid)) > 0
"""
Path('/workspace/phorogram/oracle/sim/homogeneous/check-signed-bridge.py').write_text(src)
