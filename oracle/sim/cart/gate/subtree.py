"""Full-history signed score through forced tips on the four contact examples.

See notes/cart-subtree.md for the first-exception argument. Uses the incoming
contact mass lower bounds and the first two local error bounds of positive.py.
"""
from bisect import bisect_left, bisect_right
import csv
from fractions import Fraction as F
import sys

from certify_contact import PI, ceil, floor
from positive import UNIT, roof
from winner import HERE, SHORT, data

SCALE = 10**14
STEP = F(1,25)


def decay(x):
    """Upper bound on exp(-x) for a lower bound x on the total exponent."""
    assert x >= 0
    n = min(35,floor(x))
    y = min(x-n,F(1))
    return F(100,271)**n/(1+y+y*y/2)


def entrance(length,walls):
    """Bound both exterior entrance densities by sqrt(2/pi) times c/t."""
    assert length <= F(9,4) and F(61,100)**2*F(271,100) > 1
    edges = sorted({F(0),length,*(x for w in walls for x in w.edges if 0<x<length)})
    for slope in (F(0),F(1,4)):
        # By convexity, a single wall under the tent at both ends suffices.
        def covered(a,b):
            return any(w.active((a+b)/2) and
                       all(w.at(x)[1] <= slope*min(x,length-x) for x in (a,b))
                       for w in walls)
        if all(covered(a,b) for a,b in zip(edges,edges[1:])):
            return F(61,100)+slope*F(3,2)
    raise ValueError('no entrance bound')


def deep_loss(length,walls,denominator):
    """Fraction of initial bias lost at first exceptions from depth two on."""
    limit = length*F(9,16)
    if limit <= SHORT:
        return F(0)
    cells = roof(length,walls)
    top = max(z for a,b,z in cells)
    assert top >= 0 and denominator > 0
    assert 3*115471**2 > 4*100000**2 and 768*361**2 > 10000**2
    band = max(top*F(115471,100000),limit**2*F(361,10000))
    c = entrance(length,walls)
    factor = 2*c**2*(top+band)/(PI*denominator)

    # Prefix sums of lower exponents. Only whole cells count.
    knots = [a for a,b,z in cells]+[length]
    prefix = [0]
    for a,b,z in cells:
        assert z+band > 0
        rate = PI**2/(2*(band+z)**2)
        prefix.append(prefix[-1]+floor(SCALE*(b-a)*rate))

    # At most one disjoint exceptional search starts in each bucket.
    assert STEP < SHORT/2
    total = 0
    for j in range(ceil((length-SHORT)/STEP)):
        start = SHORT/4+j*STEP
        largest = min(limit,4*(start+STEP),4*(length-start)/3)
        assert largest > SHORT
        previous = F(0)
        for i in range(32):
            low = SHORT+(largest-SHORT)*i/32
            high = SHORT+(largest-SHORT)*(i+1)/32
            a,b = start+STEP,start+low/2
            assert 0 < a < b < length
            left = bisect_left(knots,a)
            right = bisect_right(knots,b)-1
            assert left <= right
            exponent = F(prefix[right]-prefix[left],SCALE)
            prob = factor*decay(exponent)/(a*(length-b))
            total += ceil(SCALE*prob*(high**3-previous**3)/length**3)
            previous = high
    return F(total,SCALE)


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    with (HERE/'contact_sign.csv').open() as source:
        signs = {int(r['name'].split('_')[1][1:]):r for r in csv.DictReader(source)}
    with (HERE/'positive.csv').open() as source:
        local = {int(r['path']):r for r in csv.DictReader(source)}
    states = data()
    assert signs.keys() == local.keys() == states.keys()
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['path','cuts','early_hi','deep_hi','fraction_lo','score_lo'])
    for path,(length,walls,_) in states.items():
        cuts = 0
        while length*F(3,4)**cuts > SHORT:
            cuts += 1
        bias = length**3/12
        row = local[path]
        assert ceil(UNIT*bias) == int(row['bias_hi'])
        early = F(3,4)*F(int(row['parent_error']),UNIT)+F(int(row['child_loss']),UNIT)/bias
        deep = deep_loss(length,walls,F(int(signs[path]['D_lo']),UNIT))
        lower = 1-early-deep
        assert 0 <= lower <= 1
        out.writerow([path,cuts,ceil(UNIT*early),ceil(UNIT*deep),
                      floor(UNIT*lower),floor(UNIT*bias*lower)])


if __name__ == '__main__':
    main()
