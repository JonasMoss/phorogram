"""Pass the intermediate contact estimates to both signed children."""
from bisect import bisect_left
import csv
from fractions import Fraction as F
from functools import cache
import sys

from collar_pair import D, HEIGHTS, FREE, checks
from propagate import N, UNIT, value
from witness_bound import HERE, UNIT as SCALE, examples, partition, read, summarize
from witness_price import ranks, ratio, sqrt_bounds
from certify_contact import floor, ceil

DEPTH = {8:4,93:5,114:3,260:5}
SPLIT = 256


def line(h):
    return bisect_left(HEIGHTS,ceil(D*h))


@cache
def bounds(length,wall,p,q):
    """Uniform outer-line intercept and coefficients on one fraction bin."""
    x,y = length*p,length*q
    lo = sqrt_bounds(x)[0]
    hi = sqrt_bounds(y)[1]
    at = (lambda t:t/4) if wall.pin==0 else (lambda t:length-t/4)
    assert wall.active(at(x)) and wall.active(at(y))
    u = max(wall.at(at(t))[1] for t in (x,y))
    # U at the child's outside quarter, minus its chord.
    intercept = 2*u/(lo if u>=0 else hi)+(length-x)*hi/4
    slope = sqrt_bounds(1-q)[0]/2
    return intercept,slope,3*x*lo/16


def costs(length,wall,a,c,p,q,d):
    const,slope,shift = bounds(length,wall,p,q)
    outer = line(const-a*slope)
    cut = FREE if c is None or 3*p<1 else line(c/(8*slope)-shift)
    h,k = sorted((cut,outer))
    cells = range(floor(p*length*N),floor(q*length*N)+1)
    return [min(value(i,t,l,r) for i in cells)
            for t,l,r in ((1,h,k),(d,FREE,FREE),(d,cut,FREE),(d,h,k))]


def pair(length,walls,a,c,left,right,d):
    """Both orientations, no assumption about which endpoint is nearer."""
    best = [10**20]*4
    low = F(1)
    high = F(0)
    assert F(1,4)<=left<right<=F(1,2)
    assert left*SPLIT==int(left*SPLIT) and right*SPLIT==int(right*SPLIT)
    for j in range(int(left*SPLIT),int(right*SPLIT)):
        p,q = F(j,SPLIT),F(j+1,SPLIT)
        # A uniform spatial tag visits a child of length >=2 with this
        # probability. All these children are shorter than 5.
        if length*p<2:
            low = min(low,(1-q)*(length*(1-q)>=2))
        high = max(high,min(F(1),q*(length*q>=2)+(1-p)*(length*(1-p)>=2)))
        for u,v in ((walls[0],walls[1]),(walls[1],walls[0])):
            x = costs(length,u,a,c,p,q,d)
            y = costs(length,v,a,c,1-q,1-p,d)
            best = [min(old,z+w) for old,z,w in zip(best,x,y)]
    return [F(x,UNIT) for x in best],low,high


def report(path,state,rows):
    length,walls,_ = state
    d,incoming,bands = partition(path,length,rows)
    local = F(summarize(path,state,rows)[-2],SCALE)
    amounts = [[] for _ in range(4)]
    visits = []
    for a,c,mass,cross,centers in bands:
        for w,known,left,right in ranks(mass,cross,centers)[0]:
            if a is None:
                costs,low,high = [F(0)]*4,F(0),F(0)
            else:
                costs,low,high = pair(length,walls,a,c,left,right,DEPTH[path]-1)
            for column,cost in zip(amounts,costs):
                column.append((w,known,(0,cost),(0,cost)))
            visits.append((w,known,(0,low),(0,high)))
    kept = d[0]/incoming
    one,plain,cut,both = [kept*ratio(column,d) for column in amounts]
    visit_lo = ratio(visits,d)*kept
    visit_hi = 1-kept*(1-ratio(visits,d,upper=True))
    if 3*length<8:
        visit_hi = F(0)
    assert 0 <= visit_lo <= visit_hi <= 1
    assert 0 < one <= both and 0 < plain <= cut <= both
    assert local+both <= length**3/12
    return [path,DEPTH[path],floor(SCALE*visit_lo),ceil(SCALE*visit_hi),
            *(floor(SCALE*x) for x in (local,one,plain,cut,both,local+both))]


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    checks()
    with (HERE/'witness_mass.csv').open() as source:
        rows = read(source)
    with (HERE/'witness_locations.csv').open() as source:
        rows.update(read(source))
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('path cuts visit_lo visit_hi local one plain cut both total'.split())
    for path,state in examples().items():
        out.writerow(report(path,state,rows))
        sys.stdout.flush()


if __name__=='__main__':
    main()
