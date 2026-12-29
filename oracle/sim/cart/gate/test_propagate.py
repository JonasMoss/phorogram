"""Independent formulas for weighted masses and checks of the price recursion."""
import math
import unittest

import barrier as b
import collar
import collar_pair as c
import propagate as p
import propagate_long as pl


class Tangents(unittest.TestCase):
    """Floating-point diagnostics, separate from the integer lower sums."""

    def test_normal_tables(self):
        for i in range(6*b.R+1):
            x = i/b.R
            area = math.erf(x/math.sqrt(2))/2
            self.assertLessEqual(b.HALF[i]/b.P,area)
            self.assertGreaterEqual(b.HALF_UP[i]/b.P,area)
            mills = math.erfc(x/math.sqrt(2))*math.exp(x*x/2)*math.sqrt(math.pi/2)
            self.assertLessEqual(b.mills_ratio(i,False)/b.P,mills)
            self.assertGreaterEqual(b.mills_ratio(i,True)/b.P,mills)

    def test_survival(self):
        # Direct integration over the Brownian ordinate at the junction.
        for x,k,q in ((.25,.5,.75),(1,1,1),(2,2.25,4),(.5,2.25,2.5),(4,4,4)):
            step = (x+10)/16384
            a,d = [],[]
            for i in range(16384):
                y = (i+.5)*step
                v = math.exp(-.5*(x-y)**2)*(-math.expm1(-2*k*y))
                a.append(v)
                d.append(v*(-math.expm1(-2*q*y)))
            X,K,Q = (int(v*b.R) for v in (x,k,q))
            for price,terms in ((b.near_mass(X,K),a),(b.bent_mass(X,K,Q),d)):
                exact = (step*math.fsum(terms))**2/(2*math.pi)
                self.assertLessEqual(price/b.P,exact+1e-10)
                self.assertLess(exact-price/b.P,.01)

    def test_cap(self):
        def phi(x):
            return math.erfc(-x/math.sqrt(2))/2

        for z,c,top in ((-39,40,8),(-25,50,12),(0,24,33),(8,16,12),
                        (40,68,50),(128,72,128),(511,72,128)):
            best = 1
            for j in (3,5,8,12,16,24,32,48,64,88):
                h = 1+j/128
                root = math.sqrt(h*h-1)
                x = (z+c)/(b.PIN*root)
                q = c*root/(2*b.PIN)+top**1.5*h*(h-1)**2/(4*(1+h*h)*root)
                best = min(best,(phi(x+q)-math.exp(-2*x*q)*phi(q-x))**2)
            upper = b.cap_sides(z,c,top)/b.P
            self.assertGreaterEqual(upper,best-1e-12)
            self.assertLess(upper-best,.006)

    def test_suffix(self):
        # Positive total with a failing upper interval must be rejected.
        self.assertFalse(b.cap_test(None,[b.P]*(b.STOP-1)+[0],32))
        for length,top,minimum in ((33,34,205322),(96,128,325256),(128,None,325256)):
            pay = b.credits_by_pin(length,7*b.RAD//4)
            self.assertGreaterEqual(b.best_cap(top,pay)*10**6//b.UNIT,minimum)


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


class Heights(unittest.TestCase):
    def test_line_caps(self):
        # Reserves at 15/16 and 95/16 belong to the larger truncation.
        scale=pl.r.UNIT
        high=scale//4
        caps=[(high,0,[]),(high,15*scale//16,[]),(high,95*scale//16,[])]
        self.assertEqual(pl.line_caps(caps),[81632,250000])
        caps.append((scale//8,5*scale//4,[]))
        self.assertEqual(pl.line_caps(caps),[125000,250000])
        caps.append((scale//6,3*scale,[]))
        self.assertEqual(pl.line_caps(caps),[166666,250000])

    def test_orientation_and_relaxation(self):
        # Opposite arms prefer different relaxations at the same location.
        # Cost is in millionths. Zero children isolate the local payment.
        scale=pl.r.UNIT
        parents=[0]*len(pl.MAP)
        i=2*pl.r.N
        entries=[(x*scale,0,0,0,0,0,0) for x in
                 (200000,100000,10000,20000,1000,140000,60000,80000,40000)]
        data={2:[entries]*3}
        prices=pl.pointwise(data,1,3,i,[0]*i,[],parents)
        expected=[140000,100000,40000,40000,40000]
        self.assertEqual(prices,[expected[h]*scale//pl.SCALE for h in pl.MAP])

    def test_cumulative_sum(self):
        # All six conditional masses are visible, with a nonzero upper tail.
        import unittest.mock as mock
        scale=pl.r.UNIT
        entries=[(0,100000,200000,300000,400000,500000,600000)]*9
        k=[scale*x//100 for x in (23,17,11,9,6,5,4,3,2,1,0,0)]
        with mock.patch.object(pl.r,'children',return_value=k):
            prices=pl.pointwise({2:[entries]},1,1,2*pl.r.N,[],[],[0]*len(pl.MAP))
        self.assertEqual(prices,[sum(k[1:7])//10]*len(prices))


if __name__=='__main__':
    unittest.main()
