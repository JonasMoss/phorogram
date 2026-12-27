from fractions import Fraction as Q
import sys
def check(rows,w):
    rate=8
    T=10**11
    assert len(rows)==80 and len(w)==81
    margins = []
    for i, coeff in enumerate(rows):
        a,b,c = [Q(x,T) for x in coeff]
        l,r = Q(i-40,rate), Q(i+1-40,rate)
        slope=Q(rate*(w[i+1]-w[i]),T)
        b -= slope
        c += slope*l-Q(w[i],T)
        if a <= 0:
            assert 0 < i < 79
            margins.append(min(a*pt*pt+b*pt+c for pt in (l,r)))
            continue
        point = -b/(2*a)
        if i:
            point = max(point,l)
        if i < 79:
            point = min(point,r)
        margins.append(a*point*point+b*point+c)
    print([round(float(m),5) for m in margins])
    print(min(margins)*10**6//1)
check([list(map(int,r.split())) for r in open(sys.argv[2])], list(map(int,open(sys.argv[1]).readlines()[-1].split())))
