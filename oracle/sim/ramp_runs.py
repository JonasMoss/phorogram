"""Ramp oracle on [0,1]. Numerical check of notes/ramp-runs.md, not certified.
Run with --check to compare to enumeration of every stationary run.
"""
import argparse
from itertools import accumulate
from math import sqrt, inf
from random import Random
from scipy.optimize import brentq

def candidates(x, j, B, exhaustive):
    """Return tuples of occupied counts, in right-to-left order."""
    n = len(x)-2
    if exhaustive:
        def visit(left, path):
            for k in range(1, left+1):
                yield path+(k,)
                yield from visit(left-k, path+(k,))
        return set(visit(j, ()))
    result = set()
    step = 1/(16*n*n)
    # A bin ending at B has width <= B, and E <= 27.
    for cell in range(max(1, int((2/n+1/(B*n)**2)/step)), 27*16*n*n+1):
        U = cell*step
        path, offset, s = (), 0., 0
        for r in range(1, j+1):
            g2 = U - 2*(r+s)/n
            if g2 < 1/(n*n)-1e-12:
                break
            width = ((r-s)/n)/sqrt(g2)
            y = B-offset-width
            if y >= x[j-r]-1e-12 and y-step/g2 <= x[j-r+1]+1e-12:
                path += (r-s,)
                result.add(path)
                offset += width
                s = r
    return result

def solve(sample, exhaustive=False):
    x = [0., *sorted(sample), 1.]
    n = len(sample)
    # State = (number of observations to left, position).
    dp = {(0,0.): (0.,0,0,(),()), (0,x[1]): (0.,0,0,(),())}
    tested = 0
    for j in range(1,n+1):
        for B in ((x[j],x[j+1]) if j<n else (1.,)):
            best = inf
            for path in sorted(candidates(x,j,B,exhaustive)):
                tested += 1
                i = j-sum(path)
                masses = [k/n for k in path]
                c = [2*(2*r-k)/n for r,k in zip(accumulate(path),path)]
                # z is the square of the leftmost height.
                def widths(z):
                    return [p/sqrt(z+(c[-1]-a)) for p,a in zip(masses,c)]
                for A in ((0.,x[1],None) if i==0 else (x[i],x[i+1])):
                    if A is None:
                        z = 2*masses[-1]
                        prev = dp[0,0.]
                    else:
                        if A >= B or (i,A) not in dp:
                            continue
                        prev = dp[i,A]
                        z = brentq(lambda v:sum(widths(v))-(B-A),
                                   0.5/n**2, (2/(B-A))**2, xtol=1e-14)
                    cost, low, high, short, long = prev
                    t, r, bins = B, j, []
                    for k,p,w in zip(path,masses,widths(z)):
                        r -= k
                        u = t-w
                        if u < x[r]-1e-10 or u > x[r+1]+1e-10:
                            break
                        bins.append((u,t,k))
                        cost += p*p/w-2*p*(u+t)
                        t = u
                    else:
                        bins = tuple(reversed(bins))
                        if cost < best-1e-10:
                            best, lo, hi = cost, n+1, -1
                        if abs(cost-best)<=1e-10:
                            if low+len(path)<lo:
                                lo, P = low+len(path), short+bins
                            if high+len(path)>hi:
                                hi, Q = high+len(path), long+bins
            if best<inf:
                dp[j,B] = best,lo,hi,P,Q
    value,lo,hi,P,Q = dp[n,1.]
    return value+4/3,lo,hi,P,Q,tested

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sample',type=float,nargs='*')
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if args.check:
        rng = Random(314159)
        tie = (25-sqrt(13))/36
        cases = [[.25,.75],[.25,tie]]
        for n in range(1,9):
            cases += [[rng.random()**power for _ in range(n)] for power in (.5,1,3)]
            cases += [[i/(n+1) for i in range(1,n+1)], [(.5+i*1e-5) for i in range(n)]]
        totals = [0,0]
        for sample in cases:
            a,b = solve(sample),solve(sample,True)
            assert abs(a[0]-b[0])<1e-8 and a[1:3]==b[1:3], (sample,a,b)
            if sample == [.25,tie]:
                assert a[1:3]==(1,2) and abs(a[0]-1/6)<1e-12
                assert abs(a[3][0][0]-.25)<1e-12
                assert abs(a[4][0][0]-(tie-.5))<1e-12 and abs(a[4][1][0]-tie)<1e-12
            for k,res in enumerate((a,b)):
                totals[k] += res[-1]
        print(len(cases),'cases agree. Run counts (mesh, exhaustive):',totals)
    else:
        sample = args.sample or [.25,.75]
        if len(set(sample))!=len(sample) or not all(0<t<1 for t in sample):
            parser.error('expected distinct observations in (0,1)')
        for name,value in zip(('loss','m-','m+','P-','P+','runs'),solve(sample)):
            print(name,value)
