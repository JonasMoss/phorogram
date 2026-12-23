"""Exact post hoc check of fit.py for finite binary64 samples on [0,1).

All score and path decisions use integers or Fraction. The cost is quadratic
in the grid size in integer operations, with growing bit lengths.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import accumulate
from math import lcm
from fit import fit


@dataclass(frozen=True)
class Certificate:
    level: int
    path: tuple
    heights: tuple
    scores: tuple
    float_level: int
    float_path: tuple
    cv_regret: F
    path_regret: F
    squared_distance: F
    rounded_boundary_moves: int


def _level(z, n, den):
    # Leading principal determinants of the scaled hat Gram matrix.
    m = len(z)
    theta = [1, 2]
    for _ in range(2, m+1):
        theta.append(4*theta[-1] - theta[-2])
    det = 2*theta[m] - theta[m-1]

    def adj(i, j):
        return (-1)**(i+j) * theta[min(i, j)] * theta[m-max(i, j)]

    rhs = [0]*(m+1)
    trace = 0
    for i, (a, b, c) in enumerate(z):
        rhs[i] += (a+b)//den
        rhs[i+1] += (b+c)//den
        trace += a*adj(i,i) + 2*b*adj(i,i+1) + c*adj(i+1,i+1)
    v = [sum(adj(i,j)*x for j,x in enumerate(rhs)) for i in range(m+1)]
    total = sum(x*y for x,y in zip(v,rhs))
    score = F(6*m*total, det*den**2*n**2)
    if n>1:
        score -= F(12*m*(total-trace), det*den**2*n*(n-1))
    return score, [6*m*x for x in v], det*den*n


def _coarsen(z):
    # Pull two child hat pairs back to the parent. All terms in the
    # new coordinates still have denominator den**2.
    for (a,b,c),(d,e,f) in zip(z[::2],z[1::2]):
        assert (c+d)%4 == (b+e)%2 == 0
        t = (c+d)//4
        yield a+b+t, (b+e)//2+t, t+e+f


def _distance(path, heights, g, result):
    # Integrate the squared difference, including actual rounded edges.
    from bisect import bisect_right
    a = [F(i,g) for i in path]
    b = [F(float(x)) for x in result.edges]
    y = [F(float(x)) for x in result.heights]
    cuts = sorted(set(a+b))
    return sum((r-l)*(heights[bisect_right(a,l)-1] - y[bisect_right(b,l)-1])**2
               for l,r in zip(cuts,cuts[1:]))


def certify(sample, *, multiplier=1, candidate=None):
    """Check the returned binary64 fit against the exact fit of those inputs.

    path_regret compares the rounded path's recovered grid indices, using
    exact counts and the exact winning pilot. squared_distance compares the
    actual returned histogram to the canonical exact histogram.
    """
    x = [float(t) for t in sample]
    result = fit(x, multiplier=multiplier) if candidate is None else candidate
    n = len(x)
    m = 1
    while (2*m)**3 <= n:
        m *= 2
    g = m*m.bit_length()*multiplier
    m *= multiplier
    if result.grid_cells != g:
        raise ValueError("candidate uses a different grid")
    ratios = [t.as_integer_ratio() for t in x]
    den = max(q for _,q in ratios)
    z = [[0,0,0] for _ in range(m)]
    counts = [0]*g
    moves = 0
    for p,q in ratios:
        i,r = divmod(m*p,q)
        u = r*(den//q)
        z[i][0] += (den-u)**2
        z[i][1] += u*(den-u)
        z[i][2] += u*u
        k = g*p//q
        counts[k] += 1
        moves += int(p/q < k/g or p/q >= (k+1)/g)
    choices = []
    while z:
        choices.append(_level(z,n,den))
        z = list(_coarsen(z))
    choices.reverse()
    scores = tuple(v[0] for v in choices)
    level = scores.index(min(scores))
    _,q,qden = choices[level]
    stride = g//(len(q)-1)
    vals = [(stride-u)*a + u*b for a,b in zip(q,q[1:]) for u in range(stride)]
    vals.append(stride*q[-1])
    # U/(n*C) is the integral of the winning pilot up to each grid point.
    U = list(accumulate((a+b for a,b in zip(vals,vals[1:])),initial=0))
    N = list(accumulate(counts,initial=0))
    C = 2*g*stride*(qden//n)
    scale = lcm(*range(1,g+1))
    factor = [0]+[scale//w for w in range(1,g+1)]

    def edge(i,j):
        k = N[j]-N[i]
        return k*(k*C-2*(U[j]-U[i]))*factor[j-i]

    cost, parent = [0], [0]
    for j in range(1,g+1):
        value,i = min((cost[i]+edge(i,j),i) for i in range(j))
        cost.append(value)
        parent.append(i)
    path = [g]
    while path[-1]:
        path.append(parent[path[-1]])
    path = tuple(reversed(path))
    heights = tuple(F(g*(N[j]-N[i]),n*(j-i)) for i,j in zip(path,path[1:]))
    fp = tuple(round(float(t)*g) for t in result.edges)
    val = sum(edge(i,j) for i,j in zip(fp,fp[1:]))
    assert val >= cost[g]
    return Certificate(level,path,heights,scores,result.level,fp,
                       scores[result.level]-scores[level],
                       F(g*(val-cost[g]),n*n*C*scale),
                       _distance(path,heights,g,result), moves)
