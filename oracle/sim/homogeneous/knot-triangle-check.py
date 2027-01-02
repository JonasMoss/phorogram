"""Exact arithmetic for the triangle tail constants and confidence threshold."""
import argparse
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import re

def exp_lower(x):
    assert x >= 0
    s = v = Q(1)
    for i in range(1, 31):
        v *= x/i
        s += v
    return s

def constants():
    t0,t1 = Q('1.94'), Q('2.03')
    assert t0**2 <= Q('1.556')**3 and Q('1.603')**3 <= t1**2
    assert Q('.183') >= Q('.09')*t1 and Q('.291') <= Q('.15')*t0
    assert Q('1.24719')**3 <= t0
    assert Q('.8254818')**3 < Q(27,48)
    B,d,q,T,h = Q('1.029'), Q('.84'), Q('.225'), 512, Q(1,64)
    assert T/(T-14+h) < B
    assert (1-q)/(t0*(q-(1-h)/T)) < Q('1.8')
    assert q-(28-h)/T>0 and B*q/t0 < Q('.120')
    assert 2*(1-q)/t0 < Q('.8') and q/t0-Q('.09')<Q('.03')
    assert Q('.95')/6 < t0/12 and Q('.55')/6 < Q('.095')
    assert 1-2*Q('.55')*Q('.80')>Q(1,9)
    assert (B-1)*Q('.3')<Q('.009')
    assert t1*h*h/12+Q('1e-7')<Q('.00005')
    # Geometric envelope at every admissible length.
    M = Q('6.33')
    assert M*M*(1-2*Q('28.8')/64)>4
    for j in range(64,897):
        l=j*h
        x=min(B*l/Q('3.6'),2*d)
        r=B*l*x-Q('1.8')*x*x
        line=(-Q('1.39')-Q('.5')*(l-1) if l<=6 else
              -Q('2.43')-Q('.18')*(14-l))
        assert r-Q('1.54')*l <= line
    def geom(a,b):
        return 1/exp_lower(a)/(b-b*b/2)
    rho=M*(geom(Q('5.56'),Q('.5')/16)+geom(Q('9.72'),Q('.18')/16))
    assert rho<Q('.84')
    def em(x):
        return 1/exp_lower(x/16)**16
    assert 513*(Q('2.719')*32769/513)**513 < exp_lower(Q('5.2'))**512
    assert exp_lower(Q('.7'))>2
    base=Q('1.56')+Q('.029')*Q('6.5')+Q('.120')+Q('.009')+Q('.00005')
    base+=Q(2,T)*(B*(64+28*d+Q('3.2')*d*d+Q('.03'))+32+15*(t1/3+Q('.15')))
    assert base<Q('2.42')
    P=32769*M/Q('.16')*em(4*T*Q('.02'))/(4*T)
    D=65538*em(32*d*d)/(64*d)
    D2=65538*em(32*d*d)/32
    Y=em(T*(Q('.95')*Q('6.5')-Q('5.9')))/(Q('.95')*T)
    R=90_000_000*em(Q('.55')*64)/Q('.55')
    C=2000*em(Q('25.6'))/Q('1.6')
    err=P+2*B*D+Q('.029')*Y+Q(2,T)*(B*(R+28*D+Q('3.2')*D2)+C)
    assert P<Q('1e-12') and err<Q('1e-5')
    print('path ratio bound',float(rho),'tail bound',float(err))

unit = 10**12
def parse(line):
    fields=line.split()
    if len(fields)!=4 or not all(re.fullmatch(r'-?[0-9]+\.[0-9]{12}',s) for s in fields):
        raise ValueError('expected four fixed-point scores per block')
    return tuple(int(s.replace('.','')) for s in fields)

def check(rows):
    n=len(rows)
    numerators=[]
    den=2_500_010_000_000
    print('blocks',n)
    for j,col in enumerate(zip(*rows)):
        if min(col)+2_499_500_000_000<=0:
            raise SystemExit('no rejection: nonpositive shifted score')
        num=prod(2_499_500_000_000+x for x in col)
        numerators.append(num)
        print('vertex',j,'mean',sum(col)/(n*unit),'product',num/den**n)
    # Threshold checks use integers. Only display uses floats.
    num=min(numerators)
    if num < 100*den**n:
        print('99% threshold not reached')
        return
    lo,hi=0,unit
    while hi-lo>1:
        mid=(lo+hi)//2
        if num>=100*(den+mid)**n:lo=mid
        else:hi=mid
    assert num>=100*(den+lo)**n
    raw=Q(lo,unit)
    noise=raw*Q('1.24719')/Q('.225')
    print('99% lower bounds rounded down to 8 places')
    for label,val in [('raw',raw),('noise',noise),('risk',noise+Q('.8254818'))]:
        print(label,(val*10**8).__floor__()/10**8)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path',type=Path)
    parser.add_argument('--partial',action='store_true')
    args=parser.parse_args()
    if not __debug__:raise RuntimeError('enable assertions')
    constants()
    rows=[parse(line) for line in args.path.read_text().splitlines()]
    if not (len(rows)==1536 or args.partial and 0<len(rows)<1536):
        raise ValueError('expected all 1536 rows')
    check(rows)
