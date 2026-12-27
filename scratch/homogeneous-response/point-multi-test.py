from pathlib import Path
path=Path("/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py")
exec(path.read_text().split('# Homogeneous-gap §10. Test')[0])
tests = [
    ("1.6","0",".551",".73","1.25",".9"),
    ("1.8",".25",".595",".82","1.15","1.12"),
    ("2",".5",".64",".87","1.09","1.39"),
    ("2.2",".8",".695",".92","1.04","1.7"),
    ("2.35","1",".73",".95","1.02","1.96"),
    ("2.5","1.35",".785",".975","1.01","2.28"),
    ("2.7","2",".85","1","1","2.8"),
    ("2.72","2",".86","1","1","2.8"),
    ("2.74","2",".865","1","1","2.8"),
    ("2.76","2",".87","1","1","2.8"),
    ("2.8","2",".88","1","1","2.8"),
    ("3.1","3","1","1","1","3"),
]
for row in tests:
    d,p,r,a,b,z = map(Q,row)
    mu=(Q("1.96394")-r)/Q("3.18")
    alpha=3*d*(r-p*mu)
    m=bellman_bound(actions,I(d**3).sqrt(),I(p),I(alpha))
    D=d*d*(b+b*b)/12-4*a/(3*d)
    C=d*d*(2*b-b*b)/12+2*a*(2-a)/(3*d)
    sig=I(d/40).sqrt()*a*b
    e,f=gauss_tail(z)
    tail=sig*(e-I(z)*f)/(2*half_normal)
    cost=I(C)-tail-I(3)*(I(D)-sig*z)*(I(D)-sig*z)*(I(12*r).sqrt()-d)/(8*a)
    print(row,float(m),float(Q(cost.lo,I.S)),flush=True)
