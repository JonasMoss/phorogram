"""Exact checks on height bands, signed prices and uncertain normalization."""
from fractions import Fraction as F
import unittest

from witness_price import aggregate, price


class WitnessPrice(unittest.TestCase):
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


if __name__ == '__main__':
    unittest.main()
