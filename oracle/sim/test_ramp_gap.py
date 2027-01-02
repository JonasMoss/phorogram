import unittest
from fractions import Fraction as F
from itertools import combinations

from ramp_cert import solve
from ramp_gap import adaptive, check, parameters


class GapTests(unittest.TestCase):
    def test_tie(self):
        x = [F(1,5),F(7,12)]
        self.assertIsNone(check(x))
        self.assertIsNone(adaptive(2,lambda bits:x,max_rounds=2))
        for sign,expected in [(-1,(2,)),(1,(1,1))]:
            y = [x[0],x[1]+F(sign,2**90)]
            self.assertIsNone(check(y))
            cert = check(y,extra=80)
            self.assertEqual(cert.composition,expected)
            self.assertEqual(solve(y)[1:3],(len(expected),)*2)

    def test_grid(self):
        for x in combinations([F(i,6) for i in range(1,6)],2):
            cert = check(x)
            self.assertIsNotNone(cert)
            _,lo,hi,P,_ = solve(x)
            self.assertEqual((lo,hi),(len(cert.composition),)*2)
            self.assertEqual(cert.composition,tuple(k for _,_,k in P))

    def test_uncertain_input(self):
        x = [F(i,8) for i in (1,3,5,7)]
        def read(bits):
            return [u+F((-1)**i,2**bits) for i,u in enumerate(x)]
        cert = adaptive(4,read,max_rounds=1)
        self.assertEqual(cert.composition,(1,1,1,1))
        self.assertGreater(cert.radius,0)
        self.assertLessEqual(cert.radius,parameters(4)[2])
        with self.assertRaises(ValueError):
            check(x,radius=F(1,100))
        self.assertIsNone(check([F(1,2)]*2))


if __name__ == "__main__":
    unittest.main()
