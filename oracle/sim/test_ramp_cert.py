import unittest
from fractions import Fraction as F
from itertools import combinations
from z3.z3num import Numeral as N
from ramp_cert import certify, solve
from ramp_decisions import blocks, profile


class RampTests(unittest.TestCase):
    def check_bounds(self, sample, answer):
        for b in (0, 12, 80):
            upper, path = solve(sample, bits=b)
            self.assertTrue(N(str(upper-F(1,2**b))) <= answer <= N(str(upper)))
            loss, j, end = F(4,3), 0, path[0][0]
            for u,v,k in path:
                self.assertEqual(u,end)
                self.assertTrue(u<=sample[j]<=sample[j+k-1]<=v and u<v)
                j, end = j+k, v
                p = F(k,len(sample))
                loss += p*p/(v-u)-2*p*(u+v)
            self.assertEqual((loss,j,end),(upper,len(sample),1))

    def test_tie(self):
        t = (25-N(13).root(2))/36
        loss,lo,hi,P,Q = solve([N(1)/4,t])
        self.assertTrue(loss==N(1)/6 and (lo,hi)==(1,2))
        self.assertTrue(P[0][0]==N(1)/4 and Q[0][0]==t-N(1)/2 and Q[1][0]==t)

    def test_rational_tie(self):
        sample = [F(1,5),F(7,12)]
        loss,low,high,P,Q = solve(sample)
        self.assertEqual((loss.as_fraction(),low,high),(F(11,60),1,2))
        self.assertEqual(P[0][0].as_fraction(),F(1,5))
        self.assertEqual([a.as_fraction() for a,_,_ in Q],[F(1,12),F(7,12)])
        self.assertEqual(profile(sample)[1:],(1,1))

    def test_decision_blocks(self):
        sample = [F(i,8) for i in (1,3,5,7)]
        parts,counts,loss = profile(sample)
        self.assertEqual((len(parts),counts,loss),(3,0,2))
        # Two independent choices with three free cuts in the common suffix.
        keys = [(2,2,(2,),1),(2,2,(1,1),None),
                (4,4,(2,),2),(4,4,(1,1),2),(8,9,(1,1,1,1),4)]
        parts = list(blocks(keys,8))
        self.assertEqual([(b.min_bins,b.max_bins,b.max_free) for b in parts],
                         [(1,2,2),(1,2,1),(4,4,3)])

    def test_close_to_tie(self):
        t = (25-N(13).root(2))/36
        for x,m in [(t.lower(30),1),(t.upper(30),2)]:
            sample = [F(1,4),x.as_fraction()]
            value,lo,hi,*_ = solve(sample)
            self.assertEqual((lo,hi),(m,m))
            self.check_bounds(sample,value)

    def test_small(self):
        for size in (1,2):
            for sample in combinations([F(i,6) for i in range(1,6)], size):
                got = solve(sample)
                self.assertEqual(got,solve(sample,exhaustive=True))
                self.check_bounds(sample,got[0])

    def test_examples(self):
        sample = [F(1,4),F(3,4)]
        self.assertTrue(solve(sample)[0]==N(3).root(2)-N(5)/3)
        for sample in [[F(i,8) for i in (1,3,5,7)], [F(i,1000) for i in (1,2,3)]]:
            self.check_bounds(sample,solve(sample)[0])

    def test_certificate(self):
        for sample in ([F(1,4),F(3,4)], [F(i,8) for i in (1,3,5,7)]):
            value,lo,hi,P,Q = solve(sample)
            interval,_,counts,composition,bounds = certify(sample,40)
            self.assertEqual(counts,(lo,hi))
            self.assertEqual(composition,tuple(k for _,_,k in P))
            self.assertTrue(N(str(interval[0]))<=value<=N(str(interval[1])))
            for (a,b),(u,_,_) in zip(bounds,P):
                self.assertTrue(N(str(a))<=u<=N(str(b)))
        t = (25-N(13).root(2))/36
        sample = [F(1,4),t.lower(30).as_fraction()]
        self.assertEqual(certify(sample,32)[2:4],((1,2),None))
        self.assertEqual(certify(sample,160)[2:4],((1,1),(2,)))

    def test_invalid(self):
        for sample in ([],[0],[1],[F(1,2)]*2):
            with self.assertRaises(ValueError):
                solve(sample,bits=10)


if __name__ == "__main__":
    unittest.main()
