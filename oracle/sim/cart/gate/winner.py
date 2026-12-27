"""Joint height and location tests for positive signed CART cuts.

Use with contact_sum.cpp. See notes/cart-positive.md for the proof.
"""
import argparse
import csv
from fractions import Fraction as F
from io import StringIO
from pathlib import Path
import subprocess

from certify_contact import (Q, Wall, ceil, checks, encode, floor,
                             table, walls_for)

HERE = Path(__file__).parent
SHORT = F(67,100)
# Interior contrast heights, in thousandths. The last band has no upper test.
LEVELS = {4: (75,150,225), 29: (2,40,80), 69: (50,125,200,265), 1346: (20,40,60,78)}


def intervals(length, both):
    """Time mesh shared by every height and location test for this state."""
    distances = {length*F(i,16) for i in (5,6,7)}
    boundary = min(SHORT,length-SHORT)
    assert length/4 < boundary < length/2
    distances.add(boundary)
    edges = {F(0), length/2, length, *(x for w in both for x in w.edges if 0<x<length)}
    edges.update(distances)
    edges.update(length-x for x in distances)
    edges = sorted(edges)
    mesh = [F(0)]
    for a,b in zip(edges,edges[1:]):
        count = max(1,round(96*(b-a)/length))
        if ((b-a)/count).numerator <= 2048:
            mesh.extend(a+(b-a)*i/count for i in range(1,count+1))
        else:
            # Fit the duration numerator in the checked summation range.
            u,v = (b-a).as_integer_ratio()
            count = max(count,ceil(F(u,2048)))
            mesh.extend(a+F(u*i//count,v) for i in range(1,count+1))
    return sorted(distances),list(zip(mesh,mesh[1:]))


def incoming(mesh,walls):
    # Lower chord approximation. Shift enough at the first interior knots
    # to account for the unshifted contacts.
    poly = []
    for i,(a,b) in enumerate(mesh):
        h = b-a
        active = [w for w in walls if w.active((a+b)/2)]
        l,r = (min(w.at(x)[0] for w in active) for x in (a,b))
        if i == 0:
            r -= h*h/2
        elif i == len(mesh)-1:
            l -= h*h/2
        else:
            l -= h*h/8
            r -= h*h/8
        poly.append((h,floor(l*Q),floor(r*Q)))
    return poly


def clipped(length,mesh,base,level):
    # Bracket the intersection with the SAME tight incoming polygon.
    w = Wall(F(0),length,F(level,1000),F(0),F(0))
    low,high = [],[]
    for (a,b),(h,l,r) in zip(mesh,base):
        if not w.active((a+b)/2):
            low.append((h,l,r))
            high.append((h,l,r))
            continue
        (x,u),(y,v) = w.at(a),w.at(b)
        low.append((h,min(l,floor(Q*(x-h*h/8))),min(r,floor(Q*(y-h*h/8)))))
        # Either upper chord dominates the true intersection on this piece.
        s,t = ceil(Q*u),ceil(Q*v)
        high.append((h,s,t) if s+t < l+r else (h,l,r))
    return low,high


def regions(length,mesh,distances):
    mid = [(a+b)/2 for a,b in mesh]
    tests = {'left':[x < length/2 for x in mid]}
    for i,d in enumerate(distances):
        tests[f"center{i}"] = [d < x < length-d for x in mid]
    return tests


def jobs(path,length,walls,both):
    distances,mesh = intervals(length,both)
    tests = regions(length,mesh,distances)
    base = incoming(mesh,walls)
    levels = [0,*LEVELS[path]]
    caps = [clipped(length,mesh,base,y) for y in levels]
    caps.append((base,base))
    for i,y in enumerate(levels):
        low,high = caps[i]
        relaxed = caps[i+1][0]
        yield (y,'subtract'),high,True
        yield (y,'whole'),relaxed,False
        for label,mask in tests.items():
            for flag in (True,False):
                barrier = [v if inside==flag else u for u,v,inside in zip(low,relaxed,mask)]
                yield (y,label if flag else 'other_'+label),barrier,False


def calculate(binary,path,length,walls,both):
    # Identical polygons occur when a height cap is inactive on a window.
    cache = {}
    for key,poly,upper in jobs(path,length,walls,both):
        k = tuple(poly),upper
        if k not in cache:
            out = StringIO()
            out.write(table())
            encode(out,poly,False,upper)
            raw = subprocess.check_output([binary],input=out.getvalue(),text=True)
            cache[k] = int(raw)
        yield (path,*key,cache[k])


def data():
    with (HERE/'wall_states.csv').open() as source:
        return {int(r['name'].split('_')[1][1:]):walls_for(r) for r in csv.DictReader(source)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    parser.add_argument('--path',type=int,choices=list(LEVELS))
    args = parser.parse_args()
    checks(args.binary)
    print("path,threshold,test,units",flush=True)
    for num,state in data().items():
        if args.path is None or args.path == num:
            for job in calculate(args.binary,num,*state):
                print(*job,sep=',',flush=True)
