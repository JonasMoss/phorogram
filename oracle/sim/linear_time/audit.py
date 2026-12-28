"""Validate exact certificates independently and audit actual benchmark inputs."""
import csv
import math
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import numpy as np
from certificate import certify
from fit import Fit, cic_scores, split_cic_scores, fit, _scatter, _pilot, _fit_grid

HERE = Path(__file__).resolve().parent
RAW = HERE.parents[2] / ".lake" / "spline-study"


def solve(A, b):
    # Dense fraction elimination, independent of the tridiagonal formula.
    rows = [row+[v] for row,v in zip(A,b)]
    for i in range(len(rows)):
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(len(rows)):
            if j != i:
                rows[j] = [v-rows[j][i]*z for v,z in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def brute(sample):
    c = certify(sample)
    x = [F(float(t)) for t in sample]
    n = len(x)
    for k,score in enumerate(c.scores):
        m = 1<<k
        A = [[F((2 if i in (0,m) else 4) if i==j else int(abs(i-j)==1),6*m)
              for j in range(m+1)] for i in range(m+1)]
        H = [[max(F(0),1-abs(m*t-i)) for i in range(m+1)] for t in x]
        b = [sum(col)/n for col in zip(*H)]
        q = solve(A,b)
        # Refit after leaving out each observation, with fixed resolution.
        s = dot(q,b)
        if n>1:
            s -= 2*sum(dot(h,solve(A,[(n*y-v)/(n-1) for y,v in zip(b,h)]))
                       for h in H)/n
        assert score == s
        if k==c.level:
            winner = q
    g, j = c.path[-1], 1<<c.level
    assert g<=12
    def value(i):
        k = min(j*i//g,j-1)
        return winner[k]+(F(i*j,g)-k)*(winner[k+1]-winner[k])
    edges = {}
    for i in range(g):
        for r in range(i+1,g+1):
            h = F(g*sum(i<=g*t<r for t in x),n*(r-i))
            parts = [(value(k)-h,value(k+1)-h) for k in range(i,r)]
            edges[i,r] = sum(a*a+a*b+b*b for a,b in parts)/(3*g)
    def loss(path):
        return sum(edges[i,r] for i,r in zip(path,path[1:]))
    def paths():
        for mask in product((False,True),repeat=g-1):
            yield (0,)+tuple(i for i,b in enumerate(mask,1) if b)+(g,)
    best = min(paths(),key=lambda p:(loss(p),p[::-1]))
    assert best==c.path and loss(c.float_path)-loss(c.path)==c.path_regret


def row(kind, i, x):
    c = certify(x,multiplier=4 if kind=="enlarged" else 1)
    # Reproduce the earlier nearest-rounded edge convention on the stress set.
    previous = c
    if kind=="stress":
        n = len(x)
        m = max(2**k for k in range(10) if 2**(3*k)<=n)
        levels = m.bit_length()
        g = m*levels
        t = np.arange(g+1)/g
        w,counts = _scatter(x,m,g,t)
        scores,level,nodes = _pilot(n,m,w,levels)
        edges,heights,loss = _fit_grid(counts,nodes,levels,t)
        prev = Fit(edges,heights,scores,level,nodes,g,loss)
        previous = certify(x,candidate=prev)
    return dict(kind=kind,case=i,n=len(x),changed_level=int(c.level!=c.float_level),
                changed_path=int(c.path!=c.float_path),cv_regret=float(c.cv_regret),
                path_regret=float(c.path_regret),positive_regret=int(c.path_regret>0),
                l2=math.sqrt(float(c.squared_distance)),rounded_boundary_moves=c.rounded_boundary_moves,
                old_path_regret=float(previous.path_regret) if kind=="stress" else "")


def check_cic():
    """Check irregular cuts, empty bins, a spike and the grid optimum."""
    x = (np.arange(512) / 512)**2
    result = fit(x)
    edges = [0., .25, .2501, .73, 1.]
    values = cic_scores(x, [result.edges, edges, [0., 1e-200, 1.]])
    np.testing.assert_allclose(values[2], 1e200 / len(x)**2, rtol=1e-13)
    np.testing.assert_allclose(values[0], result.loss, atol=1e-13)
    # Independent two-point Gaussian quadrature on the linear pieces.
    q = result.pilot_nodes
    knots = np.linspace(0, 1, len(q))
    total = 0.
    for l, r in zip(edges, edges[1:]):
        t = np.r_[l, knots[(knots > l) & (knots < r)], r]
        width = np.diff(t)
        height = np.mean((l <= x) & (x < r)) / (r - l)
        for sign in (-1, 1):
            y = t[:-1] + width * (.5 + sign / np.sqrt(12))
            residual = np.interp(y, knots, q) - height
            total += ((width * residual) * residual).sum() / 2
    np.testing.assert_allclose(values[1], total, rtol=1e-13)


def check_split_cic():
    """Compare with direct pointwise validation on a small supplied list."""
    x = np.array([.25, .2, .45, .9, .3, .31, .8, .1, .5, .7, .25, .6, .4, .7, .8, .9])
    b = 11
    for width in [1/256, 1/32]:
        def candidates(z, w):
            assert w == width and len(z) in (b, len(x))
            np.testing.assert_array_equal(z, x[:len(z)])
            left = .25 if len(z) == b else .5
            return [[0, 1], [0, left, 1], [0, left, left + w, 1],
                    [0, .125, .25, .5, 1]]

        cuts, scores = split_cic_scores(x, width, candidates)
        expected = []
        cutoff = 1/16 if width == 1/256 else 0
        for full, train in zip(cuts, candidates(x[:b], width)):
            value = 0.
            for l, r in zip(full, full[1:]):
                mass = np.mean((x >= l) & (x < r))
                value += (1 if r-l <= cutoff else -1) * mass**2 / (r-l)
            y = np.zeros(len(x))
            for l, r in zip(train, train[1:]):
                if r-l > cutoff:
                    mask = (x >= l) & (x < r)
                    y[mask] = mask[:b].mean() / (r-l)
            expected.append(value + 2*(y[:b].mean()-y[b:].mean()))
        np.testing.assert_allclose(scores, expected, atol=1e-14)


def main():
    check_cic()
    check_split_cic()
    rng = np.random.default_rng(934201)
    for n in (1,2,8,63,64):
        brute(rng.random(n))
        brute(np.full(n,.5))
    print("Exact refits and exhaustive partitions passed.")
    rows = []
    with (RAW/"inputs.bin").open("rb") as f:
        for i in range(24):
            n = [100,500,2000,10000][i%4]
            for r in range(10):
                x = np.fromfile(f,dtype="<f8",count=n)
                assert len(x)==n
                rows.append(row("benchmark",10*i+r,x))
                rows.append(row("enlarged",10*i+r,x))
        assert not f.read(1)
    for i,n in enumerate((8,64,512,4096,10000)):
        m = max(2**k for k in range(10) if 2**(3*k)<=n)
        g = m*m.bit_length()
        a = np.arange(1,g)/g
        for b,x in enumerate((np.full(n,.5),np.resize(a,n),
                              np.resize(np.nextafter(a,0.),n),
                              np.resize(np.nextafter(a,1.),n),
                              np.arange(n)/n)):
            rows.append(row("stress",5*i+b,x))
    with (HERE/"numeric-audit.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    for kind in ("benchmark","enlarged","stress"):
        v = [r for r in rows if r["kind"]==kind]
        print(kind,len(v),"fits")
        for key in ("changed_level","changed_path","positive_regret","rounded_boundary_moves"):
            print(key,sum(r[key] for r in v))
        if kind=="stress":
            print("old positive regrets",sum(r["old_path_regret"]>0 for r in v))
        for key in ("l2","path_regret","cv_regret"):
            print("max",key,max(r[key] for r in v))


if __name__ == "__main__":
    main()
