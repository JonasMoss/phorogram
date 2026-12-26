"""Compare block skipping with the literal integer scan, including order."""
import unittest
from fractions import Fraction as F
from math import isqrt
from random import Random

from ramp_cert import bounded_widths, search


def literal(x, j, end):
    n = len(x)-2
    D = 16*n*n
    scale = 1 << (512*n*D).bit_length()
    lo = [int(a*scale) for a,b in x]
    hi = [-int(-b*scale//1) for a,b in x]
    top = -int(-end[1]*scale//1)
    seen = set()
    for cell in range(32*n+16, 27*D+1):
        s, offset, path = 0, 0, ()
        for r in range(1,j+1):
            v = cell-32*n*(s+r)
            if v < 16:
                break
            width = isqrt((4*(r-s)*scale)**2//v)
            y = top-offset-width
            if y >= lo[j-r] and (y-hi[j-r+1]-scale//(64*D))*v <= scale:
                path += (r-s,)
                if path not in seen:
                    seen.add(path)
                    yield path
                offset += width
                s = r


class BatchTests(unittest.TestCase):
    def test_integer_bisection(self):
        # Compare each width with the direct Fraction calculation,
        # including cases where the true root lies outside the bracket.
        for n, ks in [(2, (1,1)), (7, (2,1,3)), (16, (3,1,4,1,5,2))]:
            p = [F(k,n) for k in ks]
            c = [F(2*(2*sum(ks[:i])+k),n) for i,k in enumerate(ks)]
            for b in (0, 24, 97):
                scale = (1 << b)*4096*n*n
                for length in (F(1,10**25), F(32,63), F(1,2), F(1)):
                    low, high = F(1,n*n), F(25)
                    while True:
                        z = (low+high)/2
                        widths = [F(isqrt((scale*m)**2//(z+c[-1]-a)),scale)
                                  for m,a in zip(p,c)]
                        total = sum(widths)
                        if total <= length <= total+F(n,scale) or (high-low)*n**3 <= F(1,scale):
                            break
                        if total > length:
                            low = z
                        else:
                            high = z
                    self.assertEqual(bounded_widths(p,c,length,scale,n),widths)

    def check_sample(self, sample, radius):
        n = len(sample)
        boxes = [(F(0),F(0))]+[(x-radius,x+radius) for x in sample]+[(F(1),F(1))]
        for j in range(1,n+1):
            for end in boxes[j:j+2] if j < n else boxes[n+1:]:
                self.assertEqual(list(search(boxes,j,end,False)),list(literal(boxes,j,end)))

    def test_scan_order(self):
        rng = Random(123)
        for n in range(1,6):
            self.check_sample([F(k,n+1) for k in range(1,n+1)], F(0))
            sample = sorted(F(k,1000) for k in rng.sample(range(1,1000),n))
            self.check_sample(sample, F(1,16384*n*n))

    def test_narrow_gaps_and_tie(self):
        self.check_sample([F(1,5), F(7,12)], F(0))
        self.check_sample([F(1,2)+F(k,10**18) for k in range(4)], F(0))


if __name__ == "__main__":
    unittest.main()
