"""Signed one- and two-cut bounds at the four restored contact states.

Read the integer certificates contact_sign.csv and winner.csv. For the
probability and rounding arguments see notes/cart-positive.md.
"""
import argparse
import csv
import sys
from fractions import Fraction as F
from math import isqrt

from certify_contact import ERROR, PI, Q, ceil, floor
from winner import HERE, LEVELS, SHORT, data, intervals

UNIT = 10**12
SCALE = 10**8


def sqrt_lower(x):
    return F(isqrt(floor(x*SCALE*SCALE)),SCALE)


def roof(length,walls,reverse=False):
    """Upper bounds on W(x)+x(L-x)/2 over small pieces from either end."""
    edges = {length*i/512 for i in range(513)}
    edges.update(x for w in walls for x in w.edges if 0 < x < length)
    pieces = []
    knots = sorted(edges)
    for a,b in zip(knots,knots[1:]):
        active = [w for w in walls if w.active((a+b)/2)]
        top = min(max(w.at(a)[1],w.at(b)[1]) for w in active)
        # Every active wall is convex and length/2 is a knot.
        upper = top+max(a*(length-a),b*(length-b))/2
        pieces.append((a,b,F(ceil(upper*SCALE),SCALE)))
    if reverse:
        return [(length-b,length-a,t) for a,b,t in reversed(pieces)]
    return pieces


def strip(pieces,lo,hi):
    """Uniform in the child length k in [lo,hi], including a fixed root.

    Bound its signed maximum over the union of searches. On the intersection
    of searches impose the lower test in the original physical coordinates.
    """
    cap = sqrt_lower(hi**3/192)+F(1,SCALE)
    common = []
    for a,b,top in pieces:
        if b <= lo/4 or a >= 3*hi/4:
            continue
        assert 0 < a < b < lo
        small = sqrt_lower(min(a*(lo-a),b*(lo-b))/lo)
        cap = max(cap,top/small)
        if a >= hi/4 and b <= 3*lo/4:
            x = min(b,max(a,hi/2))
            large = sqrt_lower(x*(hi-x)/hi)+F(1,SCALE)
            common.append((b-a,top,large))
    assert common
    cap = F(ceil(cap*SCALE),SCALE)
    rate = 0
    for h,top,radius in common:
        width = top+cap*radius
        assert width > 0
        rate += floor(10**6*PI**2*h/(2*width**2))
    # L2 contraction across the static strips. Use e > 2.7.
    exponent = min(60,rate//10**6)
    return cap,rate,14/F(27,10)**exponent


def exceptions(length,walls,denominator):
    # Use the same two entrance segments for the parent and every child.
    for contact,x in zip(walls,[F(1,8),length-F(1,8)]):
        assert contact.active(x) and contact.at(x)[1] <= F(1,32)
    assert SHORT/4 > F(1,8)
    base = roof(length,walls)
    cap,rate,mass = strip(base,length,length)
    start,end = max(length/4,SHORT),3*length/4
    steps = 32
    edges = [start+(end-start)*j/steps for j in range(steps+1)]
    child_loss = F(0)
    for pieces in (base,roof(length,walls,True)):
        for a,b in zip(edges,edges[1:]):
            child_loss += F(3,4)*(b/length)**3*strip(pieces,a,b)[2]
    return cap,rate,mass/denominator,child_loss/denominator


def read_jobs():
    rows = {}
    with (HERE/'winner.csv').open() as source:
        for r in csv.DictReader(source):
            key = int(r['path']),int(r['threshold']),r['test']
            assert key not in rows
            rows[key] = int(r['units'])
    return rows


def bounds(path,levels,rows,sign):
    """Lower masses for each band and each query, on the full contact law."""
    denom = F(int(sign['D_hi']),UNIT)
    positive = F(int(sign['pos_lo']),UNIT),F(int(sign['pos_hi']),UNIT)
    results = {}
    names = ['left',*(f'center{i}' for i in range(4))]
    for y in levels:
        subtract = F(rows.pop((path,y,'subtract')),Q)+ERROR
        band = {}
        for key in ['whole',*names,*('other_'+s for s in names)]:
            mass = F(rows.pop((path,y,key)),Q)-ERROR
            band[key] = max(F(0),(mass-subtract)/denom)
        results[y] = band
    slack = positive[1]-sum(row['whole'] for row in results.values())
    assert slack >= 0
    for band in results.values():
        band['upper'] = band['whole']+slack
        for name in names:
            assert band[name]+band['other_'+name] <= band['upper']
    return positive,results


def step_sum(ranges,values,lower):
    """Telescoping estimate of a step function on ordered location cells."""
    total = F(0)
    for i,x in enumerate(values):
        change = x-(values[i-1] if i else 0)
        lo,hi = ranges[i]
        total += change*(lo if (change>=0)==lower else hi)
    return total


def summaries(length,distances,positive,bands):
    # s = shorter fraction. Assign boundary equality to the forced side.
    cuts = [F(1,4),*(d/length for d in distances),F(1,2)]
    ranges = [positive]
    for i in range(len(distances)):
        key = f'center{i}'
        lo = sum(b[key] for b in bands.values())
        hi = positive[1]-sum(b['other_'+key] for b in bands.values())
        assert 0 <= lo <= hi
        ranges.append((lo,hi))
    # Values are fractions of the root bias. For each location cell
    # evaluate the endpoints with the same flags for forced children.
    gain,forced,missing,second = [],[],[],[]
    for a,b in zip(cuts,cuts[1:]):
        s = (a+b)/2
        short = s*length <= SHORT
        long = (1-s)*length <= SHORT
        assert not long or short
        g = [3*u*(1-u) for u in (a,b)]
        f = [u**3*short+(1-u)**3*long for u in (a,b)]
        first = [1-x-y for x,y in zip(g,f)]
        # A nonforced child pays at least 37/64 of its bias outside
        # the strip exception, and its full bias through length 4*.67/3.
        limit = 4*SHORT/3
        loss = [u**3*(b*length>limit)+(1-u)**3*((1-a)*length>limit) for u in (a,b)]
        assert min(first) >= 0 and max(loss) <= F(27,64)+F(1,64)
        gain.append(g)
        forced.append(f)
        missing.append(first)
        second.append(F(27,64)*max(loss))

    def bracket(values):
        return (step_sum(ranges,list(map(min,values)),True),
                step_sum(ranges,list(map(max,values)),False))
    return bracket(gain),bracket(forced),bracket(missing),step_sum(ranges,second,False)


def wall_test(length,w,mode):
    """Check a departing wall's normalized contrast on its search overlap."""
    a = max(w.edges[0],length/4)
    b = min(w.edges[1],3*length/4)
    assert a < b
    if mode == 'rise' or mode == 'band':
        assert w.active(0) and a == length/4
    else:
        assert mode == 'fall' and w.active(length) and b == 3*length/4
    points = {a+(b-a)*i/256 for i in range(257)}
    if mode == 'band':
        assert a < length-SHORT < b
        points.add(length-SHORT)
    points = sorted(points)
    def q(z):
        return z*(length-z)
    for x,y in zip(points,points[1:]):
        # N is concave. Bound it above with the convex wall plus max q/2.
        low = min(w.at(t)[0]+q(t)/2 for t in (x,y))
        high = max(w.at(t)[1] for t in (x,y))+q(min(y,max(x,length/2)))/2
        qlo,qhi = min(q(x),q(y)),q(min(y,max(x,length/2)))
        assert 0 < low <= high
        if mode == 'band':
            assert low**2*length > F(60,1000)**2*qhi
            if y <= length-SHORT:
                assert high**2*length < F(78,1000)**2*qlo
            continue
        # H=N/sqrt(q/length). Bound the sign of 2qN' - q'N.
        span = w.b-w.a
        tilt = (w.wb-w.wa)/span+(length-w.a-w.b)/2
        ds = []
        for t in (x,y):
            r = sqrt_lower((t-w.a)*(w.b-t)/span)
            for radius in (r,r+F(1,SCALE)):
                ds.append(tilt+w.m*(w.b+w.a-2*t)/(2*span*radius))
        vals = [2*v*d-(length-2*t)*u for v in (qlo,qhi) for d in ds
                for t in (x,y) for u in (low,high)]
        if mode == 'rise':
            assert min(vals) > 0
        else:
            assert max(vals) < 0


def discard(length,walls,bands):
    if len(walls) < 3:
        return F(0)
    # Right wall never needed in the left child. For the left wall
    # in the right child we have either monotonicity or a narrow band.
    wall_test(length,walls[1],'fall')
    assert walls[1].edges[0] >= length/4
    if walls[0].edges[1] > 3*length/4:
        # In the right child beyond the search the old left wall can
        # still be active. Compare N=W+q/2 with the retained right wall.
        a = 3*length/4
        ends = [a,min(length,walls[0].edges[1])]
        old = min(walls[0].at(x)[0]+x*(length-x)/2 for x in ends)
        keep = max(walls[1].at(x)[1] for x in ends)+a*(length-a)/2
        assert old > keep
        wall_test(length,walls[0],'rise')
        return F(0)
    wall_test(length,walls[0],'band')
    assert length/2 <= SHORT and 78 in bands and not any(60 < y < 78 for y in bands)
    # A nonforced right child here implies a left-half winner.
    return F(27,64)*(bands[60]['upper']-bands[60]['other_left'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--joint',action='store_true',help='print height and location bounds')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('enable assertions')
    rows = read_jobs()
    with (HERE/'contact_sign.csv').open() as source:
        signs = {int(r['name'].split('_')[1][1:]):r for r in csv.DictReader(source)}
    out = csv.writer(sys.stdout,lineterminator='\n')
    if args.joint:
        out.writerow(['path','above','through','whole_lo','whole_hi','left_lo','right_lo',
                      *(f'{k}{i}_lo' for i in range(4) for k in ('center','edge'))])
    else:
        out.writerow('path,cap,rate,parent_error,child_loss,left_lo,right_lo,split_lo,split_hi,'
                     'forced_lo,forced_hi,one_lo,one_hi,full_two_lo,discard_hi,three_two_lo,bias_hi'.split(','))
    for path,(length,walls,both) in data().items():
        sign = signs[path]
        positive,bands = bounds(path,[0,*LEVELS[path]],rows,sign)
        if args.joint:
            for (y,b),z in zip(bands.items(),[*LEVELS[path],'inf']):
                out.writerow([path,y,z,floor(UNIT*b['whole']),ceil(UNIT*b['upper']),
                              floor(UNIT*b['left']),floor(UNIT*b['other_left']),
                              *(floor(UNIT*b[f'{prefix}center{i}']) for i in range(4)
                                for prefix in ('','other_'))])
            continue
        left,right = (sum(row[k] for row in bands.values()) for k in ('left','other_left'))
        assert left+right <= positive[1]
        cap,rate,error,child = exceptions(length,walls,F(int(sign['D_lo']),UNIT))
        drop = discard(length,walls,bands)
        distances,_ = intervals(length,both)
        gain,forced,missing,second = summaries(length,distances,positive,bands)
        bias = length**3/12
        # Bias times (one minus missing credit) includes the stopped paths.
        # The same failure event covers both signs at the incoming node.
        split = gain[0]-F(3,4)*error, gain[1]
        one = 1-missing[1]-F(3,4)*error, 1-missing[0]
        two = max(one[0],1-second-F(3,4)*error-child)
        three = max(one[0],two-drop)
        assert 0 < split[0] <= split[1] <= F(3,4)*positive[1]
        assert 0 <= forced[0] <= forced[1] <= positive[1]
        assert 0 < one[0] <= one[1] <= 1 and one[0] <= three <= two <= 1
        def lo(x):
            return floor(UNIT*bias*x)
        def hi(x):
            return ceil(UNIT*bias*x)
        out.writerow([path,ceil(cap*UNIT),rate,ceil(error*UNIT),hi(child),
                      floor(left*UNIT),floor(right*UNIT),lo(split[0]),hi(split[1]),
                      lo(forced[0]),hi(forced[1]),lo(one[0]),hi(one[1]),lo(two),hi(drop),
                      lo(three),hi(F(1))])
    assert not rows


if __name__ == '__main__':
    main()
