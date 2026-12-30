"""Exact checks on height bands, signed prices and uncertain normalization."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import unittest
import math

from witness_price import retained_arm, retained_price, retained_overlap, shifted_price
from witness_price import height_rate, height_bracket, height_prefix, pressure_bands, pressure_data
from witness_price import aggregate, height_fold, height_surplus, location_price, pointwise_limit, price


class WitnessPrice(unittest.TestCase):
    def test_excursion_box(self):
        # (63)-(65) in cart-walls.md. All displayed elementary
        # estimates use rational upper or lower bounds.
        pi=F(22,7)
        e=sum(F(1,math.factorial(i)) for i in range(9))+F(10,9*math.factorial(9))
        K=F(142,1000)
        self.assertGreater(9/(pi*e**3),K)
        p,q,A=F(51,100),F(49,100),F(21,10)
        lo,hi=F(7,10),F(715,1000)
        self.assertTrue(lo**2==q and hi**2>=p)
        self.assertLess(A*(2*p-1),F(1,20))
        self.assertTrue(lo/4-hi/10>0 and hi/4-lo/20<F(15,100))
        self.assertLess(F(1,10)/(2*lo)+A*hi*(1-q-F(1,4)),F(47,100))
        self.assertGreater(F(1021,1000)**2,1/(4*q-1))
        self.assertGreater(F(102,100)**2,4*p-1)
        u,v=F(15,100),F(47,100)
        R=1+F(4,5)*(u*F(1021,1000)+v*F(102,100))+2*u*v
        self.assertLess(R,F(165,100))
        c,r=F(3,4),1/(4*q)
        L=F(79,100)
        self.assertGreater(q*((c-r)/(1-r))**2,L**2*c*(1-c))
        self.assertGreater(F(627,1000)**2,pi/8)
        self.assertLess((1+15*F(165,100)**2/K)*F(627,1000)/L,230)

    def test_anchor(self):
        # Finite Markov bridge with positive likelihood-ratio transitions.
        # Reveal sites 1 through 4, with the later test at site 3.
        states=range(3)
        kernel=[[5,2,1],[2,4,2],[1,2,5]]
        paths=list(product(states,repeat=5))
        def weight(path):
            p=(1,)+path+(1,)
            return math.prod(kernel[a][b] for a,b in zip(p,p[1:]))
        def project(measure,start):
            ans={}
            for path,wt in measure.items():
                key=path[start:]
                ans[key]=ans.get(key,0)+wt
            return ans
        def l1num(ref,act,m,n):
            return sum(abs(n*w-m*act.get(x,0)) for x,w in ref.items())
        weights={path:weight(path) for path in paths}
        m=sum(weights.values())
        prior=[project(weights,i) for i in (1,3)]
        def mass(test):
            return sum(w for path,w in weights.items() if test(path))
        early=mass(lambda x:x[1]==0)
        late=mass(lambda x:x[3]==0)
        cov=m*mass(lambda x:x[1]==x[3]==0)-early*late
        self.assertGreater(cov,0)
        for cuts in paths:
            actual={p:w for p,w in weights.items() if all(
                a<=b for a,b in zip(p,cuts))}
            n=sum(actual.values())
            d,e=[l1num(r,project(actual,i),m,n) for r,i in zip(prior,(1,3))]
            self.assertLessEqual(cov*d,(cov+m*m)*e)
            if cuts[0]==cuts[4]==2:
                joint=sum(w for p,w in actual.items() if p[3]==0)
                self.assertGreaterEqual((joint*m-late*n)*m*m,cov*n*(m-n))

    def test_budget(self):
        from witness_price import budget_price
        # Two locations, each active for one unit of time. Save credit
        # for the first and use the total mass cap on the second.
        n=128
        delta=F(1,n)
        v=1/(2-(1-delta)**n)
        zero=(0,0,0,[])
        bands=[]
        knots=[(v,[1-v,0])]
        for i in range(n):
            k=1+i*delta
            bands.append((delta,k,k+delta,[(1,1,0,[(1,1)]),zero]))
            knots.append((v,[v*(1-(1-delta)**(n-i-1)),0]))
        for i in range(n):
            k=2+i*delta
            bands.append((delta,k,k+delta,[zero,(1,1,0,[])]))
            knots.append((v*(2*n-1)/(2*n+i),[0,0]))
        w=budget_price(1,1,knots,bands)
        self.assertEqual(w,v*(2*n-1)/(3*n-1))
        self.assertTrue(F('0.407573')<w<F('0.407574'))
        # Raising the last knot alone breaks the
        # required fall of the aggregate price on the final band.
        with self.assertRaises(ValueError):
            budget_price(1,1,knots[:-1]+[(w+F(1,10**12),[0,0])],bands)
        with self.assertRaises(ValueError):
            budget_price(1,1,[(v,[1-v,1])]+knots[1:],bands)
        # The smaller coefficient applies for favorable atom prices.
        data=[(1,2,3,[(1,4,1,[])])]
        self.assertEqual(budget_price(2,2,[(2,[0]),(1,[0])],
                                      [(1,4,5,data[0][3])]),1)
        with self.assertRaises(ValueError):
            budget_price(2,2,[(2,[0]),(1,[0])],data)
        with self.assertRaises(ValueError):
            budget_price(2,2,[(2,[0]),(2,[2])],[(1,2,3,[(1,4,3,[])])])

    def test_joint_price(self):
        from witness_price import joint_price
        rows=[[(1,6),(1,2)],[(1,0),(1,6)]]
        self.assertEqual(location_price(5,[(1,rows[0]),(3,rows[1])]),F(21,8))
        self.assertEqual(joint_price(5,1,rows)[0],F(13,4))
        # Check feasibility, normalization and equality independently.
        for prices in product((0,2,7),repeat=6):
            cells=list(zip((1,2,3,0,2,4),prices))
            rows=[cells[i:i+2] for i in range(0,6,2)]
            v,h,ratios=joint_price(5,1,rows)
            den,actual,cost=1,h,5*h
            prev=[h,h]
            for row,g in zip(rows,ratios):
                for x,y in zip(prev,g):
                    self.assertTrue(0<=y<=min(x,actual/den))
                den+=sum(b for b,d in row)
                actual+=sum(y*b for y,(b,d) in zip(g,row))
                cost+=sum(y*b*d for y,(b,d) in zip(g,row))
                prev=g
            self.assertEqual((actual,cost),(den,v*den))
        for mass,rows in [(0,[]),(1,[[],[(1,2)]]),(1,[[(-1,1)]])]:
            with self.assertRaises(ValueError):
                joint_price(0,mass,rows)

    def test_midpoint_profile_start(self):
        # cart-walls.md, (50). Lower integral of the degree-11 Taylor
        # polynomial for exp(-z) with z=x^2/2. Round down before squaring.
        self.assertGreater(1733**2,3*10**6)
        self.assertGreater(1415**2,2*10**6)
        self.assertLess(F(797,1000)**2,F(7,11))  # pi < 22/7
        bounds=[]
        for i in range(1,9):
            x=F(3500*8-i*1733,1415*8)
            value=797*sum((-1)**j*x**(2*j+1)/(2**j*math.factorial(j)*(2*j+1))
                          for j in range(12))
            bounds.append(math.floor(value))
        self.assertEqual(bounds,[978,968,954,936,911,879,838,787])
        self.assertGreater(sum((2*i+1)*p*p for i,p in enumerate(bounds)),48*10**6)

    def test_flux_start(self):
        # The wider truncation for the averaging step above length 12.
        self.assertGreater(173206**2,3*10**10)
        self.assertGreater(141422**2,2*10**10)
        self.assertLess(F(7977,10000)**2,F(7,11))
        weights=[]
        for i in range(1,15):
            x=F(350000*8-i*173206,141422*8)
            val=7977*sum((-1)**j*x**(2*j+1)/(2**j*math.factorial(j)*(2*j+1))
                         for j in range(12))
            weights.append(math.floor(val))
        total=sum((2*i+1)*p*p for i,p in enumerate(weights))
        self.assertEqual(total,8345872724)
        self.assertGreater(F(total,64*10**8),F(13,10))
        self.assertLess(1/(1-F(1,100)),F(1011,1000))

    def test_pair_table(self):
        from propagate_long import check_prices
        value=[20-i for i in range(21)]+[21-i for i in range(13)]
        table=[a+b for i,a in enumerate(value) for b in value[:i+1]]
        self.assertEqual(check_prices(table,288,0),0)
        # The long line through the first slope must dominate its short
        # counterpart even when the other endpoint is free.
        table[21*22//2+20]=19
        with self.assertRaises(AssertionError):
            check_prices(table,288,0)

    def test_pressure(self):
        with Path(__file__).with_name('pressure.txt').open() as f:
            boxes=pressure_data(f)
        for j,credit,w,n in ((36,False,2954733,1),(36,True,2954733,1),
                             (37,False,3005471,1),(37,True,3007644,128)):
            def knots(v):
                bands=pressure_bands(j,boxes[j],v,credit=credit)
                return height_bracket(((d/n,c,a) for d,c,a in bands for _ in range(n)),
                                      whole=True)
            self.assertTrue(all(lo>=0 for lo,hi in knots(w)))
            self.assertTrue(any(hi<0 for lo,hi in knots(w+1)))

    def test_height_prefix(self):
        first,second,last=height_prefix(F(1,2),[1,-3,5])
        self.assertEqual(first,(1,1))
        self.assertLess(second[1],0)
        self.assertGreater(last[0],0)
        # Exact exponent one gives 1/e, between the stated decimals.
        lo,hi=height_prefix(F(1000,1033),[0,1])[-1]
        self.assertTrue(F(".3678794411714423")<lo<hi<F(".3678794411714424"))
        with self.assertRaises(ValueError):
            height_prefix(1,[0])

    def test_height_bracket(self):
        arms=[(F(1,2),F(1,2))]
        def bands(n):
            return [(F(1,n),-F(11,10),arms)]*n
        self.assertEqual(height_bracket(bands(1),1)[-1],(-F(1,5),F(2,5)))
        lo,hi=height_bracket(bands(256),1)[-1]
        self.assertEqual(lo,height_rate(bands(256),1)[-1])
        self.assertTrue(F(".2205")<lo<hi<F(".2225"))
        self.assertLess(height_bracket([(1,-2,arms)],1)[-1][1],0)
        with self.assertRaises(ValueError):
            height_bracket([(2,0,arms)])
        # A rise followed by a plateau in the rate.
        rising=[(F(1,4),1,[(1,2)])]*4
        lo,hi=height_bracket(rising)[-1]
        self.assertTrue(lo<2.5-math.log(2)<hi)

    def test_height_rate(self):
        arm = [(F(1,2),F(1,2))]
        strip = (F(1,2),-F(11,10),arm)
        self.assertEqual(height_rate([(1,1,[]),strip,strip]),
                         [0,1,F(3,5),F(1,15)])
        self.assertIsNone(height_rate([(1,1,[]),(1,-F(11,10),arm)]))
        for x,c,b in product(range(3),range(-3,3),(0,1,2,4)):
            arms=[(1,1),(2,b)]
            knots=height_rate([(1,c,arms)],x)
            def works(y):
                rate=lambda t: c+sum(min(a,d*t) for a,d in arms)
                return y-x<=min(rate(x),rate(y))
            if knots:
                y=knots[-1]
                self.assertTrue(works(y) and y>=0)
                self.assertFalse(works(y+F(1,100)))
            for i in range(41):
                z=F(i,4)
                if works(z):
                    self.assertTrue(knots and knots[-1]>=z)

    def test_shifted_price(self):
        rows=[(1,0,0),(-F(1,2),F(1,4),F(3,4)),(-F(3,4),F(1,4),F(3,4))]
        self.assertEqual(shifted_price(rows),(F(3,16),[1,1,F(3,4)]))
        with self.assertRaises(ValueError):
            shifted_price([(0,1,1)])
        for c,d,a,b in product((-2,0,1),(-1,0,2),(0,1,2),(0,1,3)):
            value,x=shifted_price([(1,0,0),(c,a,b),(d,1,1)])
            def cost(y,z):
                return (1+c*y+d*z+max(0,(a+b)*y-b)+max(0,2*z-y))
            self.assertEqual(value,cost(*x[1:]))
            self.assertTrue(0<=x[2]<=x[1]<=x[0]==1)
            for i in range(9):
                for j in range(i+1):
                    self.assertLessEqual(value,cost(F(i,8),F(j,8)))

    def test_location_price(self):
        # In the relaxed problem a band can keep or discard each site.
        # Compare all two-band choices, including zeros and signed costs.
        for x,y,z in product((-1,0,2),repeat=3):
            rows = [[(1,x),(0,z),(2,y)],[(3,z),(5,x),(1,y)]]
            bands = list(zip([1,4],rows))
            values = [F(1)]
            for d,pairs in bands:
                def means(t):
                    for keep in product((0,1),repeat=len(pairs)):
                        cells = [(m,p) for (m,p),k in zip(pairs,keep) if k]
                        yield (d*t+sum(m*p for m,p in cells))/(d+sum(m for m,_ in cells))
                values = [w for t in values for w in means(t)]
            self.assertEqual(location_price(1,bands),min(values))
        with self.assertRaises(ValueError):
            location_price(1,[(0,[(1,0)])])
        with self.assertRaises(ValueError):
            location_price(1,[(1,[(-1,0)])])

    def test_pointwise_limit(self):
        moment,mass = pointwise_limit()
        self.assertLess(moment,F('1.201'))
        self.assertGreater(mass,F('.94'))

    # Length 3 gives tau=3/8, minimum signal 9/8 and minimum gain 81/64.
    def test_threshold_and_tail(self):
        def band(a,c):
            return price(3,a,c,(1,1),(0,0))
        self.assertEqual(band(None,0).floor,F(81,64))
        self.assertEqual(band(0,F(3,8)).floor_upper,0)
        self.assertEqual(band(F(1,3),F(1,2)).floor,0)
        self.assertEqual(band(F(3,8),F(1,2)).floor,F(25,64))
        self.assertEqual(band(1,2).floor,0)
        self.assertEqual(band(3,None).floor,F(81,64))

    def test_signed_winner(self):
        # Between 1/20 and 1/5 mass is outside the central region. The
        # high price charges that mass a negative amount, using 1/5.
        args = (3,0,F(1,4),(F(3,10),F(9,20)),(F(1,4),F(3,10)))
        central = [(F(3,8),F(1,4),F(1,4))]
        p = price(*args,central)
        self.assertEqual(p.lam,F(405,256))
        self.assertEqual(p.winner,(F(81,64)-p.lam)/5)
        self.assertEqual(p.total,p.winner+p.lam/4)
        self.assertGreater(p.total,price(*args).total)
        for lam in [0,F(81,64),F(3,2),2]:
            self.assertGreaterEqual(p.total,price(*args,central,lam=lam).total)

    def test_total_mass(self):
        # For nonpositive and small-positive masses x,y the lower score is
        # (81/64)(x+1)/(x+y). It is minimized at x=1, y=2, an interior D.
        bands = [(None,0,(1,3),(0,1)), (0,F(3,8),(1,2),(1,1)),
                 (F(3,8),None,(0,0),(0,0))]
        p = aggregate(3,bands,(2,4))
        self.assertEqual(p.total,F(27,32))
        self.assertEqual(p.upper,F(81,64))
        self.assertGreater(p.total,p.winner+p.bonus)


class HeightOrder(unittest.TestCase):
    def test_vertices(self):
        # Exhaust the endpoint choices of all four multipliers.
        steps = [F(3,4),F(1,2),F(1,3),0]
        for w in product((-2,0,3),repeat=len(steps)):
            def cost(p):
                value,x = 0,1
                for r,u in zip(p,w):
                    x *= r
                    value += x*u
                return value
            choices = product(*[(s,1) for s in steps])
            self.assertEqual(height_fold(w,steps),min(map(cost,choices)))

    def test_sign(self):
        # Separate mass intervals with the same crossing rate give -3/4.
        # The ordered comparison gives a positive lower surplus.
        bands = [((3,3),(4,4),1,0,1),((2,2),(4,4),4,-1,-1),
                 ((1,1),(3,3),0,0,1)]
        self.assertEqual(height_surplus(bands),F(3,4))

    def test_missing_tail(self):
        rows = [((1,1),(2,2),2,1,1),((0,0),(3,3),1,-1,0),
                ((0,0),(1,1),0,0,4),((0,0),(0,0),0,-1,1)]
        self.assertEqual(height_surplus(rows),F(1,2))
        # If all tight masses vanish, include the empty prefix.
        self.assertEqual(height_surplus(rows[1:]),-1)

    def test_intervals(self):
        # Worst loose mass is in the interior at the kink of the price.
        self.assertEqual(height_surplus([((1,1),(2,5),3,-2,2)]),-6)
        self.assertEqual(height_surplus([((1,1),(2,5),2,1,2)]),F(2,5))
        with self.assertRaises(ValueError):
            height_fold([1],[2])



class RetainedPrice(unittest.TestCase):
    def test_positive_overlap(self):
        rows = retained_overlap()
        self.assertEqual(len(rows),5)
        self.assertTrue(all(exp>=9211 for _,_,exp in rows))

    def test_two_generations(self):
        leaf = [(0,0),(1,0)]
        c = retained_price([(F(1,2),i,leaf,leaf) for i in (0,4)])
        d = retained_price([(F(1,4),0,leaf,leaf),(F(3,4),2,leaf,leaf)])
        self.assertEqual(c,[(0,0),(F(1,2),0),(1,2)])
        self.assertEqual(d,[(0,0),(F(1,4),0),(1,F(3,2))])
        arm = retained_arm(c,F(3,4))
        self.assertEqual(arm,[(0,0),(F(2,3),0),(1,F(4,3))])
        cases = [(F(1,2),0,arm,d),(F(1,2),2,c,[(0,0),(1,1)])]
        out = retained_price(cases)
        self.assertEqual(out,[(0,0),(F(1,12),0),(F(1,3),F(1,2)),
                              (F(7,12),F(5,4)),(F(3,4),F(13,6)),(1,F(47,12))])
        def options(p,price,left,right):
            for (x,v),(y,w) in product(left,right):
                yield p*x*y,p*(x*y*price+v*y+x*w)
        points = {(x+y,v+w) for (x,v),(y,w) in product(*(options(*r) for r in cases))}
        # Attainability at all vertices and a supporting line along
        # each edge certify the whole convex envelope.
        self.assertTrue(all(pt in points for pt in out))
        for (x,v),(y,w) in zip(out,out[1:]):
            self.assertTrue(all((t-v)*(y-x)>=(w-v)*(s-x) for s,t in points))

    def test_validity(self):
        for a in [0,-1,2]:
            with self.assertRaises(ValueError):
                retained_arm([(0,0),(1,1)],a)
        with self.assertRaises(ValueError):
            retained_price([(F(1,2),1,[(0,0),(1,0)],[(0,0),(1,0)])])
        with self.assertRaises(ValueError):
            retained_arm([(0,0),(1,1),(1,2)],1)


if __name__ == '__main__':
    unittest.main()
