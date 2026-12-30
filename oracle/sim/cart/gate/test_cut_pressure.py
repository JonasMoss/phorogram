"""Integer certificate of (78) in oracle/notes/cart-walls.md."""
from bisect import bisect_right
from functools import cache
from math import isqrt
import unittest


class CutPressure(unittest.TestCase):
    def test_three_payments(self):
        unit, n = 10**9, 500
        self.assertEqual(unit % (n*n), 0)
        self.assertEqual(unit % 250, 0)

        def profile(v, prices=lambda a: 0):
            # Construct an a >= 0 with q + a' - za + prices(a) >= v.
            # Levels, q and prices are all in billionths.
            b = peak = 0
            self.assertLessEqual(v, 4*unit)  # zero extension outside [-2,4]
            for i in range(-2*n, 4*n):
                t = i + 1
                q = min((5*n//2)**2, i*i, t*t) * (unit//(n*n))
                # Round h upwards, then check the lower price over
                # the whole segment. A decrease of c is strict.
                c = prices(b)
                while True:
                    y = b*n*n + (v-c-q)*n
                    h = max(0, -(-(y+t*b)//(n*n)), -(-y//(n*n-t)))
                    m = prices(min(b,h))
                    if m >= c:
                        break
                    c = m
                self.assertGreaterEqual(q*n + (h-b)*n*n - max(t*b,t*h)
                                        + prices(min(b,h))*n, v*n)
                self.assertGreaterEqual(h, 0)
                peak = max(peak,h)
                b = h
            self.assertEqual(b, 0)
            return peak

        step = unit//250
        peaks = [profile(j*step) for j in range(170)]
        self.assertEqual(peaks, sorted(peaks))
        self.assertEqual(peaks[0], 0)

        def theta(q):
            # Argument in 64ths, result rounded down to thousandths.
            t = isqrt((64+3*q)*10**6//64) - isqrt(3*q*10**6//64) - 1
            self.assertTrue(0 < t < 1000)
            self.assertLessEqual(12*q*t*t*10**6, 64*(10**6-t*t)**2)
            return t

        pairs = [(theta(64-p),theta(p+1)) for p in range(16,32)]

        def parent(floor, target):
            @cache
            def prices(b):
                def child(t):
                    j = bisect_right(peaks, t*b//1000) - 1
                    return max(floor, j*step)
                return min(child(l)+child(r) for l,r in pairs)
            return profile(target, prices)

        self.assertEqual(parent(0, 1260000000), 1994141175)
        self.assertEqual(parent(325000000, 1400000000), 1997246167)
        self.assertLess(1997246167, 2*unit)
        self.assertGreaterEqual(34**3, 64*96*25//4)
        self.assertGreaterEqual(3*21**3, 64*64*25//4)


if __name__ == '__main__':
    unittest.main()
