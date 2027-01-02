"""Produce exact rational second-order cone feasibility queries as QF_NRA.

Example: python ramp_cones.py two 1/5 7/12 > tie.smt2
The output is a decision instance. No numerical optimization happens here.
See ../notes/ramp-cones.md for the reduction and its Lean proof boundary.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

import z3 as z


def backward(x, j, b):
    """Nonempty prefixes of the Lean decoder, stopping at count zero.

    x includes the two sentinels. A state (j,b) is the knot (x[b],j).
    Outputs are cumulative counts in decreasing order.
    """
    n = len(x) - 2
    scale = 8192 * n**3
    # Positions are in units of 1/scale. Keep the exact fractional offset
    # of x[b], and precompute the integer upper bounds on travelled lengths.
    room = [int((x[b]-x[i])*scale) for i in range(j)]
    need = [(x[b]-x[i+1])*scale for i in range(j)]
    seen = set()
    for cell in range(864*n*n+1):
        k, offset, path = j, 0, ()
        for i in range(j-1, -1, -1):
            v = cell - 64*n*(k-i)  # (U - 2q) in units of 1/(32n²)
            # Lean has sqrt(t)=0 for t<=0 and division by zero returns 0.
            width = isqrt(32*((k-i)*scale)**2//v) if v > 0 else 0
            end = offset + width
            if i and (end > room[i] or (v > 0 and v*(need[i]-end) > 2*scale)):
                continue
            # If no positive index passed, Nat.findGreatest returns zero.
            path += (i,)
            if path not in seen:
                seen.add(path)
                yield path
            if i == 0:
                break
            cell -= 128*n*(k-i)
            k, offset = i, end


@dataclass(frozen=True, order=True)
class Edge:
    left: tuple
    right: tuple
    inside: tuple  # cumulative counts strictly between the endpoints

    def terms(self, x):
        i, a = self.left
        j, b = self.right
        counts = (i,) + self.inside + (j,)
        p = [F(v-u, len(x)-2) for u, v in zip(counts, counts[1:])]
        bounds = [(x[a], x[a] if i else x[1])]
        bounds += [(x[k], x[k+1]) for k in self.inside]
        bounds.append((x[b], x[b]))
        return p, bounds


def network(sample):
    x = [F(0), *sorted(map(F, sample)), F(1)]
    n = len(sample)
    if not n or any(a >= b for a, b in zip(x, x[1:])):
        raise ValueError("expected distinct interior rational observations")
    src, dst = (0, 0), (n, n+1)
    nodes = [src] + [(j, b) for j in range(1, n+1) for b in (j, j+1)]
    edges = set()
    for j, b in nodes[1:]:
        # A single occupied bin reaches each vertex, even a dead end.
        edges.add(Edge(src, (j, b), ()))
        for path in backward(x, j, b):
            i = path[-1]
            for a in ((i, i+1) if i else (0,)):
                if a < b:
                    edges.add(Edge((i, a), (j, b), path[-2::-1]))
    return x, nodes, sorted(edges)


def query(sample, question, k=None):
    """Return a solver containing a single feasibility instance.
    min-le and max-ge take inclusive thresholds. min-gt and max-lt are
    their respective complements. one and two mean equality or strict gap.
    """
    x, nodes, edges = network(sample)
    n = len(sample)
    src, dst = nodes[0], nodes[-1]
    solver = z.SolverFor('QF_NRA')
    value = z.Real('value')  # loss with 4/3 omitted

    def upper(tag):
        net = {v: z.RealVal(0) for v in nodes}
        cost, count = z.RealVal(0), z.RealVal(0)
        for idx, edge in enumerate(edges):
            p, bounds = edge.terms(x)
            key = f'{tag}_{idx}'
            f = z.Real(key+'_flow')
            solver.add(f >= 0)
            net[edge.left] -= f
            net[edge.right] += f
            count += len(p)*f
            places = []
            for i, (l, u) in enumerate(bounds):
                if l == u:
                    places.append(f*l)
                else:
                    a = z.Real(f'{key}_place_{i}')
                    solver.add(f*l <= a, a <= f*u)
                    places.append(a)
            for i, mass in enumerate(p):
                a, b = places[i:i+2]
                t = z.Real(f'{key}_t_{i}')
                solver.add(t >= 0, b >= a, t*(b-a) >= (f*mass)**2)
                cost += t - (a+b)*(2*mass)
        for v in nodes:
            solver.add(net[v] == int(v == dst)-int(v == src))
        solver.add(cost <= value)
        return count

    def lower(tag, price, target):
        potentials = {v: z.Real(f'{tag}_d_{v[0]}_{v[1]}') for v in nodes}
        solver.add(potentials[src] == 0, potentials[dst] >= target)
        for idx, edge in enumerate(edges):
            p, bounds = edge.terms(x)
            key = f'{tag}_{idx}'
            coefficients = [z.RealVal(0)]*len(bounds)
            base = price*len(p)
            for i, mass in enumerate(p):
                h, r = z.Reals(f'{key}_h_{i} {key}_r_{i}')
                solver.add(h*h <= r)
                base += h*(2*mass)
                coefficients[i] += r - 2*mass
                coefficients[i+1] -= r + 2*mass
            for i, ((l,u), c) in enumerate(zip(bounds, coefficients)):
                if l == u:
                    base += c*l
                else:
                    m = z.Real(f'{key}_min_{i}')
                    solver.add(m <= c*l, m <= c*u)
                    base += m
            solver.add(potentials[edge.right]-potentials[edge.left] <= base)

    if question not in ('one', 'two') and (k is None or not 0 <= k <= n):
        raise ValueError("provide a threshold in [0,n]")
    count = upper('a')
    if question in ('two', 'min-le', 'max-ge'):
        lower('base', z.RealVal(0), value)
        if question == 'two':
            solver.add(count+1 <= upper('b'))
        elif question == 'min-le':
            solver.add(count <= k)
        else:
            solver.add(count >= k)
    elif question in ('one', 'min-gt', 'max-lt'):
        p, inv = z.Reals('price inverse')
        solver.add(p >= 0, inv >= 0, p*inv >= 1)
        if question == 'one':
            d = z.Real('offset')
            lower('plus', p, value+d)
            lower('minus', -p, value-d)
        elif question == 'min-gt':
            lower('plus', p, value+p*(k+1))
        else:
            lower('minus', -p, value-p*(k-1))
    else:
        raise ValueError(question)
    return solver


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('question', choices=['one','two','min-le','min-gt','max-ge','max-lt'])
    parser.add_argument('sample', nargs='+', type=F)
    parser.add_argument('-k', type=int)
    args = parser.parse_args()
    print(query(args.sample,args.question,args.k).to_smt2())
