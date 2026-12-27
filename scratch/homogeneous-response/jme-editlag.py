from pathlib import Path
p=Path('oracle/sim/homogeneous/check-lag.py')
s=p.read_text()
s=s.replace('def kernels', '''def gap_charge(variance, y):
    # Upper bound E(-y-S)_+^2 by rounding the standard deviation up.
    scale = 10**9
    sd = Q(isqrt(int(variance*scale**2))+1, scale)
    x = y/sd
    assert 0 < x < 4
    e = mass = 0
    for i in range(49, -1, -1):
        e = 1-e*x*x/(2*(i+1))
        mass = Q(1, 2*i+1)-mass*x*x/(2*(i+1))
    density = Q('.3989422')
    assert 2*Q('3.141593')*density**2 < 1 and min(mass,e) > 0
    v = (sd**2+y*y)*(Q(1,2)-density*x*mass)-sd*y*density*e
    return Q(-(-v*scale//1), scale)


def paired_gain(d, l0, rho, k, cap, variance):
    # Covariances of k*DH on the half-lag grid.
    filters = [(d,rho), (l0,1-rho)]
    def triangle(i, j, u):
        shifts = [(-1,1), (0,-2), (1,1)]
        return sum(a*b*max(0,u+x*i+y*j)**3 for x,a in shifts
                   for y,b in shifts)/(6*i*i*j*j)

    def cov(u):
        return sum(a*b*triangle(i,j,u) for i,a in filters for j,b in filters)

    b0,b1,b2,b3,b4 = (cov(i*d/2) for i in range(5))
    c0, c1, c2 = k*k*2*(b0-b2), k*k*(b1-b3), k*k*(2*b2-b0-b4)
    assert c0 == variance
    scale = 10**9
    def root(x):
        return isqrt(int(x*scale**2))
    a, b = root((3*c0+c2-4*c1)/2), root((c0-c2)/2)
    # First quadrant in two sectors, t = tan(angle) in [0,1].
    n = 256
    total = 0
    for x,y in [(a,b), (b,a)]:
        for i in range(n):
            r = max(0, x*n-(y+1)*(i+1), y*i-(x+1)*n)
            if not r:
                continue
            den = n*n+(i+1)**2
            q = Q(r*r, 2*scale**2*den)
            v = 1
            for j in range(12,0,-1):
                v = 1+cap*v/(q*j)
            total += (q*(1-1/v)*n*scale//den)
    return 2*Q(total,scale)/Q('3.141593')


def kernels''')
s=s.replace('Degree 5 interpolation from six', 'Degree 7 interpolation from eight').replace('    n = 5\n','    n = 7\n')
s=s.replace('a, t, r, c):','a, t, r, c, y, h, cap):').replace('q = (1-weight)*d/6','assert 0 < y < d and h > 0 and cap > 0\n    q = (1-weight)*d/6')
s=s.replace('penalty = charge(c, 6*k*k*bb, r)','''penalty = charge(c, 6*k*k*bb, r)
    gain = paired_gain(d, l0, rho, k, cap, 6*k*k*bb)
    cost = gap_charge(6*bb, y)/(2*h)''')
s=s.replace('(r*r*(1-d/l)-penalty','((r*r-cap)*(1-d/l)+gain-penalty')
s=s.replace('return l*l*(lower-(1+q*t)*target)','''gap = l-d
        den = 1+h*gap**2/(5*d*d)
        ramp = (1-y/d)**2*gap**3/(12*l*den)
        return den*l*l*(lower+ramp-cost-(1+q*t)*target)''')
s=s.replace('z**4*test(1/z) if z else q*t/12','z**6*test(1/z) if z else q*t*h/(60*d*d)')
s=s[:s.index('# d, target')]+'''# d, target, l0, rho, k, weight, a, t, r, c, y, h, cap
for row in [
    '1.552 .581 3.40643 .54185 .62958 .9885 1.71156 .87182 1.42251 1.75682 .45716 2.04484 .01882',
'''
import ast
for line in Path('/workspace/jmequadout').read_text().splitlines():
    d,t,data=line.split(' ',2)
    if float(d)<1.6 or float(d)>2.5:continue
    x=ast.literal_eval(data)[:-1]
    if x[3]==1.0: x[3]=.999999;x[5]=1
    target=int(float(t)*1000-.06)/1000
    s+='    '+repr(' '.join([d,str(target)]+[str(round(v,6)) for v in x]))+',\n'
p.write_text(s+''']:
    check(*map(Q,row.split()))
''')
