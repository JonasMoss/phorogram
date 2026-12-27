"""Turn saved directed contact sums into raw local score bounds."""
import argparse
import csv
from fractions import Fraction as F
from pathlib import Path
import sys

from certify_contact import ERROR, Q, ceil, floor
from witness_mass import CENTERS, HERE, examples, jobs, levels, location_jobs
from witness_price import aggregate, sqrt_bounds


UNIT = 10**12


def read(source):
    rows = {}
    for r in csv.DictReader(source):
        key = int(r['path']),r['height'],r['witness'],int(r['upper'])
        assert key not in rows and int(r['units']) >= 0
        rows[key] = F(int(r['units']),Q)
    return rows


def diff(top,base):
    assert base[0] <= top[1]
    return max(F(0),top[0]-base[1]),top[1]-base[0]


def partition(path,length,rows):
    """The band and witness bounds refer to the same inner incoming polygon."""
    def interval(height,test=''):
        lo,hi = (rows[path,str(height),str(test),i] for i in (0,1))
        assert lo <= hi
        return max(F(0),lo-ERROR),hi+ERROR
    heights = levels(length)
    d = interval('base')
    incoming = rows[path,'incoming','',1]+ERROR
    assert 0 < d[0] <= d[1] <= incoming
    bands = []
    zero = (F(0),F(0))
    for a,c in zip([None,*heights],[*heights,None]):
        mass = diff(d if c is None else interval(c),zero if a is None else interval(a))
        if c is not None and c<=2500:
            y = max(c,heights[1])
            missed = diff(interval(c,y),zero if a is None else interval(a,y))
            cross = diff(mass,missed)
        else:
            cross = zero  # deliberately omit tests in the upper tail
        centers = []
        if a is not None:
            for num in CENTERS:
                # Subtract an upper bound on all paths capped at a. Each
                # mixed test certifies a strict side of the location cut.
                def side(label):
                    low = rows[path,str(a),label+str(num),0]-ERROR
                    return max(F(0),low-interval(a)[1])
                centers.append((F(num,16),side('center'),mass[1]-side('edge')))
        bands.append((None if a is None else F(a,1000),
                      None if c is None else F(c,1000),mass,cross,centers))
    return d,incoming,bands


def min_bonus(b,a,c):
    """Lower bound on I-F, using that both depend on the same signal."""
    if c == 0:
        return 7*b/16
    if c is None:
        return F(0)
    if c*c <= b/16:
        return 9*b/16
    # Minimum signal S_min = 3 tau. On the part above tau the bonus
    # is (m*(2*S-m))_+. Its minimum at fixed S is at a band endpoint.
    s = sqrt_bounds(9*b/16)[0]
    low = max(a,s/3)
    assert 0 < low <= c
    return max(F(0),min(x*(2*s-x) for x in (low,c)))


def summarize(path,state,rows):
    length = state[0]
    d,incoming,bands = partition(path,length,rows)
    coarse = aggregate(length,[band[:4] for band in bands],d)
    score = aggregate(length,bands,d)
    # Use a second price at most I-F on the whole band to bound the
    # gain pointwise even when the optimized price is larger.
    gain = sum(min_bonus(length**3/12,a,c)*w[0] for a,c,_,w,_ in bands)
    scale = d[0]/incoming
    floor_lo = score.floor*scale
    score_lo = score.total*scale
    gain_lo = gain/incoming
    assert 0 < gain_lo and floor_lo+gain_lo <= score_lo <= length**3/12
    prob_lo = sum(w[0] for _,_,m,w,_ in bands)/incoming
    assert score_lo >= coarse.total*scale
    assert 0 < prob_lo <= scale <= 1
    return [path,str(length),floor(UNIT*d[0]),ceil(UNIT*incoming),
            *(floor(UNIT*x) for x in (scale,prob_lo,floor_lo,coarse.total*scale,score_lo,gain_lo))]


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',type=Path,default=HERE/'witness_mass.csv')
    parser.add_argument('--locations',type=Path,default=HERE/'witness_locations.csv')
    args = parser.parse_args()
    with args.input.open() as source:
        rows = read(source)
    with args.locations.open() as source:
        locations = read(source)
    assert not rows.keys() & locations.keys()
    rows.update(locations)
    states = examples()
    expected = {(p,str(h),str(y),i) for path,state in states.items()
                for generator in (jobs,location_jobs) for (p,h,y,i),_,_ in generator(path,state)}
    assert rows.keys()==expected
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('path length D_inner_lo D_hi kept_lo witness_lo floor_lo height_lo score_lo gain_lo'.split())
    for path,state in states.items():
        out.writerow(summarize(path,state,rows))


if __name__=='__main__':
    main()
