"""Transfer two signed cuts to nearby contact envelopes, retaining full history."""

import argparse
import csv
from fractions import Fraction as F
import sys

from certify_contact import Q, barriers, ceil, checks, evaluate, floor, knots
from positive import UNIT
from winner import HERE, data


def pad(poly,length,direction):
    """Add or subtract an upper polygon for .001 min(x,L-x)."""
    result = []
    x = F(0)
    for h,l,r in poly:
        y = x+h
        a,b = min(x,length-x),min(y,length-y)
        if x < length/2 < y:
            a = b = length/2
        result.append((h,l+direction*ceil(Q*a/1000),r+direction*ceil(Q*b/1000)))
        x = y
    assert x == length
    return result


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    args = parser.parse_args()
    checks(args.binary)
    with (HERE/'positive.csv').open() as source:
        scores = {int(r['path']):r for r in csv.DictReader(source)}
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['path','tight_lo','loose_hi','two_lo','increment_lo'])
    for path,(length,walls,both) in data().items():
        low,high = barriers(knots(length,both,128),walls,False)
        pair = pad(low,length,-1),pad(high,length,1)
        (c,u), = evaluate(args.binary,[(pair,False)])
        assert 0 < c <= u
        b = length**3/12
        # The pathwise payment is unchanged on the common event.
        # The extra cut contributes at most the remaining child bias.
        row = scores[path]
        full = F(int(row['full_two_lo']),UNIT)
        first = F(int(row['one_hi']),UNIT)
        loss = b*(u-c)/u
        two = full-loss
        increment = full-first-F(7,16)*loss
        assert 0 < increment <= two <= b
        out.writerow([path,floor(c*UNIT),ceil(u*UNIT),floor(two*UNIT),floor(increment*UNIT)])
        sys.stdout.flush()


if __name__ == '__main__':
    main()
