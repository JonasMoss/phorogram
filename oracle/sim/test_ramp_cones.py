"""Small exact certificates and comparisons against the exhaustive solver."""
import unittest
from fractions import Fraction as F
from itertools import combinations

import z3 as z
from ramp_cones import network, query
from ramp_cert import solve


def pin_witness(solver, sample, uses, prices):
    """Pin flows, local placements and dual supports to known rational values.

    Only linear constraints remain. The two test samples share the one-bin
    optimum at 1/5, and have either zero or positive slack for two bins.
    """
    x, nodes, edges = network(sample)
    solver.add(z.Real('value') == F(-23,20))
    for tag, count in uses.items():
        for idx, edge in enumerate(edges):
            key = f'{tag}_{idx}'
            p, bounds = edge.terms(x)
            a, b = edge.left, edge.right
            f = int(not edge.inside and
                    (((a,b) == ((0,0),(2,3))) if count == 1 else
                     ((a,b) in [((0,0),(1,2)),((1,2),(2,3))])))
            solver.add(z.Real(key+'_flow') == f)
            t = F(1,5) if count == 1 else F(1,12)
            for i, (l,u) in enumerate(bounds):
                if l != u:
                    solver.add(z.Real(f'{key}_place_{i}') == t*f)
    for tag, price in prices.items():
        if price:
            solver.add(z.Real('price') == abs(price), z.Real('inverse') == 1/abs(price))
            solver.add(z.Real('offset') == abs(price))
        for i, b in nodes:
            potential = [0,1-2*x[b]+price,F(-23,20)+price][i]
            solver.add(z.Real(f'{tag}_d_{i}_{b}') == potential)
        for idx, edge in enumerate(edges):
            h = {(0,1):F(1),(1,2):F(6,5),(0,2):F(5,4)}
            counts = (edge.left[0],)+edge.inside+(edge.right[0],)
            for i, pair in enumerate(zip(counts,counts[1:])):
                solver.add(z.Real(f'{tag}_{idx}_h_{i}') == h[pair])
                solver.add(z.Real(f'{tag}_{idx}_r_{i}') == h[pair]**2)


class ConeTests(unittest.TestCase):
    def test_closed_tie(self):
        sample = [F(1,5), F(7,12)]
        for q,k,uses in [('two',None,{'a':1,'b':2}),('min-le',1,{'a':1}),
                         ('max-ge',2,{'a':2})]:
            solver = query(sample,q,k)
            pin_witness(solver,sample,uses,{'base':F(0)})
            self.assertEqual(solver.check(),z.sat)
        self.assertEqual(solve(sample)[1:3],(1,2))

    def test_price(self):
        sample = [F(1,5), F(1,2)]
        p = F(1,100)
        for q,k,prices in [('one',None,{'plus':p,'minus':-p}),
                           ('min-gt',0,{'plus':p}),('max-lt',2,{'minus':-p})]:
            solver = query(sample,q,k)
            pin_witness(solver,sample,{'a':1},prices)
            self.assertEqual(solver.check(),z.sat)
        self.assertEqual(solve(sample)[1:3],(1,1))

    def test_coverage(self):
        # Reconstruct maximal free runs of both exact witnesses.
        for sample in combinations([F(i,6) for i in range(1,6)],2):
            x, nodes, edges = network(sample)
            for path in solve(sample,exhaustive=True)[3:]:
                prev = nodes[0]
                j, inside = 0, ()
                for _, b, k in path:
                    j += k
                    anchor = next((t for t in (j,j+1) if b.is_rational()
                                   and x[t] == b.as_fraction()),None)
                    if anchor is None:
                        inside += (j,)
                    else:
                        self.assertTrue(any((e.left,e.right,e.inside)==(prev,(j,anchor),inside)
                                            for e in edges))
                        prev, inside = (j,anchor), ()
                self.assertEqual(prev,nodes[-1])


if __name__ == '__main__':
    unittest.main()
