"""Directed contact sums for the competing-peak test on intermediate CART nodes.

Run with a compiled contact_sum.cpp. See notes/cart-knot-error.md for the
integration allowance. All coordinates use rational or directed arithmetic.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction as F
from io import StringIO
from math import comb, factorial
from pathlib import Path
import subprocess

from certify_contact import (ERROR, ORDER, PI, Q, T, ceil, checks, encode, floor,
                             root, table, walls_for)

HERE = Path(__file__).parent
LIMIT = 11*Q  # two +LIMIT endpoints encode a free segment
MESH = 64
CENTERS = (5,6)  # sixteenths of the length


def examples():
    with (HERE/'mid_states.csv').open() as source:
        return {int(row['name'].split('_')[1][1:]):walls_for(row,5)
                for row in csv.DictReader(source)}


def levels(length):
    """Finite height thresholds in thousandths. First positive one covers tau."""
    tau = root(length**3/192)*1000//T+1
    assert (tau-1)**2 <= 10**6*length**3/192 <= tau**2
    return [0,tau,*(i for i in range(250,2501,250) if i>tau+50),
            *(i for i in (3000,3500,4000) if F(i,1000)**2 <= 64*(3*length/16)**3)]


def incoming(length,walls,both):
    edges = sorted({F(0),length,*(x for w in both for x in w.edges if 0<x<length)})
    times = [F(0)]
    for a,b in zip(edges,edges[1:]):
        count = ceil(MESH*(b-a)/length)
        times.extend(a+(b-a)*i/count for i in range(1,count+1))
    low,high = [],[]
    for a,b in zip(times,times[1:]):
        h = b-a
        ends = [(w.at(a),w.at(b)) for w in walls if w.active((a+b)/2)]
        if not ends:
            low.append((h,LIMIT,LIMIT))
            high.append((h,LIMIT,LIMIT))
            continue
        # The lower chord stays pinned at either contact. Elsewhere drop
        # both ends by h^2/8. An upper chord of any one active wall suffices.
        l = min(x[0] for x,y in ends)
        r = min(y[0] for x,y in ends)
        if a == 0:
            r -= h*h/2
        elif b == length:
            l -= h*h/2
        else:
            l -= h*h/8
            r -= h*h/8
        assert max(l,r)<11
        low.append((h,floor(l*Q),floor(r*Q)))
        _,u,v = min((x[1]+y[1],x[1],y[1]) for x,y in ends)
        assert max(ceil(u*Q),ceil(v*Q))<LIMIT
        high.append((h,ceil(u*Q),ceil(v*Q)))
    return times,low,high


def cap(times,base,level,up):
    """Bracket the intersection with one fixed lower incoming polygon."""
    length = times[-1]
    m = F(level,1000)
    # |C_m''| <= 1, including caps with a concave part.
    assert 0 <= m and m*m <= 64*(3*length/16)**3
    convex = m*m <= 16*(3*length/16)**3
    poly = []
    for a,b,(h,l,r) in zip(times,times[1:],base):
        if a<length/4 or b>3*length/4:
            poly.append((h,l,r))
            continue
        def vertex(x):
            q = x*(length-x)
            value = m*(root(q/length)+int(up))/T-q/2
            if up:
                return ceil(Q*(value+(0 if convex else h*h/8)))
            return floor(Q*(value-h*h/8))
        u,v = vertex(a),vertex(b)
        assert max(u,v)<LIMIT
        if up:
            poly.append((h,u,v) if u+v<l+r else (h,l,r))
        else:
            poly.append((h,min(l,u),min(r,v)))
    return poly


def bottoms(times,y,up):
    length = times[-1]
    result = []
    for x in times[1:-1]:
        if y is None or x<length/4 or x>3*length/4:
            result.append(-LIMIT)
            continue
        q = x*(length-x)
        lower = -q/2-F(y,1000)*(root(q/length)+int(up))/T
        value = (floor if up else ceil)(lower*Q)
        assert -LIMIT <= value <= LIMIT
        result.append(value)
    return result


def jobs(path,state):
    length,walls,both = state
    times,base,high = incoming(length,walls,both)
    yield (path,'incoming','',1),high,bottoms(times,None,True)
    heights = levels(length)
    for up in (False,True):
        yield (path,'base','',int(up)),base,bottoms(times,None,up)
        for i,height in enumerate(heights):
            poly = cap(times,base,height,up)
            yield (path,height,'',int(up)),poly,bottoms(times,None,up)
            # Each finite band (a,c] uses y=c except for m<=0. At 0 both
            # neighboring bands share the upward rounded tau threshold.
            tests = {x for x in heights[i:i+2] if 0<x<=2500}
            for y in sorted(tests):
                yield (path,height,y,int(up)),poly,bottoms(times,y,up)


def location_jobs(path,state):
    """Mixed caps on whole mesh segments in a central or outer region."""
    length,walls,both = state
    times,base,_ = incoming(length,walls,both)
    heights = levels(length)
    lower = {y:cap(times,base,y,False) for y in heights}
    lower[None] = base
    for a,c in zip(heights,[*heights[1:],None]):
        for num in CENTERS:
            d = num*length/16
            for label in ('center','edge'):
                poly = []
                for i,(x,z) in enumerate(zip(times,times[1:])):
                    inside = d<=x and z<=length-d
                    outside = z<=d or x>=length-d
                    relax = inside if label=='center' else outside
                    poly.append(lower[c if relax else a][i])
                yield (path,a,label+str(num),0),poly,bottoms(times,None,False)


def calculate(job):
    binary,(key,poly,low) = job
    out = StringIO()
    out.write(table())
    encode(out,poly,False,bool(key[-1]),low)
    return (*key,int(subprocess.check_output([binary],input=out.getvalue(),text=True)))


def error_checks():
    gauss = F(1,(2*ORDER+1)*comb(2*ORDER,ORDER)**2*2**(2*ORDER))
    delta = 22*65000**2*gauss
    assert (91+delta)*(1+delta)**300 < 100
    tail = 2*36*512/F(27,10)**44
    assert 300*100**2*delta+tail < ERROR


def midpoint_check(binary):
    """Check the two entrance laws and a lower cutoff against a flat excursion."""
    length = F(7,2)
    poly = [(length/16,0,0)]*16
    low = [-LIMIT]*15
    low[7] = -Q
    def mass(up):
        return F(calculate((binary,((0,0,0,up),poly,low)))[-1],Q)
    # The flat mass with midpoint gap <= 1 is
    # 4/(pi L^2) * sum_k (-2/L)^k (1/(2k+1)-1)/k!.
    # From k=1 the terms alternate and decrease in magnitude.
    def partial(n):
        return sum((-2/length)**k*(F(1,2*k+1)-1)/factorial(k) for k in range(1,n+1))
    lo = 4*partial(20)/((PI+F(1,10**20))*length**2)
    hi = 4*partial(21)/(PI*length**2)
    assert mass(0)-ERROR <= lo <= hi <= mass(1)+ERROR
    low[7] = 0
    assert mass(0) == mass(1) == 0


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--locations',action='store_true')
    states = examples()
    parser.add_argument('--path',type=int,choices=list(states))
    args = parser.parse_args()
    checks(args.binary)
    error_checks()
    midpoint_check(args.binary)
    generator = location_jobs if args.locations else jobs
    pending = [(args.binary,job) for path,state in states.items()
               if args.path in (None,path) for job in generator(path,state)]
    print('path,height,witness,upper,units',flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for row in pool.map(calculate,pending):
            print(*row,sep=',',flush=True)


if __name__=='__main__':
    main()
