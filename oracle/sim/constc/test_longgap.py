# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Cross-check the factorized operator in §3n by direct integration."""
from math import sinh, sqrt
from unittest import TestCase, main

from flint import arb, ctx

import longgap
from test_chain import nodes


def integrate(f, *breaks):
    # Split at every Green kernel kink, then use four-point Gaussian rules.
    marks = [0, *sorted(breaks), 1]
    return sum(weight*f(s) for a, b in zip(marks, marks[1:])
               for j in range(8)
               for s, weight in nodes(a+(b-a)*j/8, a+(b-a)*(j+1)/8))


def direct(t, s, u):
    y, eta = sqrt(2)*t, (950+96*t)/1000

    def K(a, b):
        return sinh(y*min(a, b))*sinh(y*(1-max(a, b)))/(y*sinh(y))

    def M(a, b):
        return (2+t*min(a, b))*(2+t*(1-max(a, b)))/(4+t)

    def right(v):
        return eta*K(v, u)-integrate(lambda w: K(v, w)*M(w, u), v, u)

    return -M(s, u)+t**3*(eta*right(s)-integrate(lambda v: M(s, v)*right(v), s, u))


class LongGapTest(TestCase):
    def test_green_products(self):
        with ctx.workprec(100):
            for t in (2.875, 3.5, 5.0):
                bilinear, basis, _ = longgap.kernel(arb(t), (950+96*arb(t))/1000)
                for s, u in ((0, 0.5), (0.125, 0.25), (0.375, 0.875),
                             (0.25, 0.75), (0.625, 0.625), (0.75, 1)):
                    with self.subTest(t=t, s=s, u=u):
                        factored = bilinear(basis(arb(s)), basis(arb(1-u)))
                        self.assertAlmostEqual(float(factored), direct(t, s, u), delta=1e-9)


if __name__ == "__main__":
    main()
