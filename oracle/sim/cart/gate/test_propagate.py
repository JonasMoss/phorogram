"""Independent formulas for weighted masses and checks of the price recursion."""
import math
import unittest

import collar
import collar_pair as c
import propagate as p


class Passage(unittest.TestCase):
    def test_free(self):
        c.checks()

    def test_one_endpoint(self):
        # Compare to the reflection formula integrated by Simpson's rule.
        for w in (-1,0,1):
            other = collar.column(w*collar.D)
            for h,(lo,hi) in zip(collar.WALLS,other):
                i = c.HEIGHTS.index(h*c.D//collar.D)
                a,b = c.strip(-c.LIMIT,w*c.D,i,c.FREE)
                scale = math.sqrt(math.pi/2)/collar.Q
                self.assertLessEqual(a/c.Q,hi*scale)
                self.assertLessEqual(lo*scale,b/c.Q+1e-10)

    def test_two_endpoints(self):
        # Gaussian positive-part product for Var=3/4 and correlation 1/3.
        i = c.HEIGHTS.index(0)
        a,_ = c.strip(-c.LIMIT,c.LIMIT,i,i)
        r = 1/3
        expected = math.sqrt(math.pi/2)*.75/(2*math.pi)*(
            math.sqrt(1-r*r)+r*(math.pi/2+math.asin(r)))
        self.assertLess(a/c.Q,expected)
        self.assertLess(expected,c.denominator(i,i)/c.Q)


class Payments(unittest.TestCase):
    def test_tips_first(self):
        self.assertEqual(p.value(p.CUTOFF-1,0),4*(p.CUTOFF-1)**3)
        self.assertEqual(p.value(p.CUTOFF,0),0)

    def test_constraints(self):
        h = c.HEIGHTS.index(0)
        i = 2*p.N
        self.assertLess(p.value(i,1),p.value(i,1,h))
        self.assertLess(p.value(i,1,h),p.value(i,1,h,h))
        self.assertGreater(p.value(i,2,h,h),p.value(i,1,h,h))

    def test_cut_slopes(self):
        # Diagnostic only. The price computation uses integer square roots.
        for i in range(p.CUTOFF,p.MAX+1):
            for _,cap,_ in p.steps(p.signal(i)):
                if cap<=0:
                    continue
                for k in range(i//4-1,i-i//4+1):
                    h = p.cut_state(i,k,cap)
                    if h==c.FREE:
                        continue
                    self.assertGreaterEqual(3*k,i+1)
                    upper = cap/p.M/(4*math.sqrt((i-k-1)/i))-3*(k/p.N)**1.5/16
                    self.assertLessEqual(upper,c.HEIGHTS[h]/c.D+1e-14)

    def test_thresholds(self):
        for a in range(1,37):
            rows = p.steps(a)
            self.assertLessEqual(rows[0][1],0)
            for (_,m,s),(_,n,t) in zip(rows,rows[1:]):
                self.assertLessEqual(m,n)
                self.assertLessEqual(s,t)


if __name__=='__main__':
    unittest.main()
