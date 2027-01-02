"""Finite checks of deterministic ingredients for the proposed price constant."""
from fractions import Fraction
from itertools import combinations
from math import comb


def rank_mod(rows, p=101):
    # A lower bound on real rank by reduction of integer rows modulo p.
    pivots = {}
    for row in rows:
        while row:
            i = min(row)
            if i not in pivots:
                r = pow(row[i], -1, p)
                pivots[i] = {j: v*r % p for j, v in row.items()}
                break
            r = row[i]
            row = row.copy()
            for j, v in pivots[i].items():
                a = (row.get(j, 0)-r*v) % p
                if a:
                    row[j] = a
                else:
                    row.pop(j, None)
    return len(pivots)


def rank_check():
    total = 0
    for d in range(2, 9):
        rows = [{i: 1} for i in range(d)]+[{i: 1, i+1: 1} for i in range(d-1)]
        for n in range(1, len(rows)+1):
            for subset in combinations(rows,n):
                assert 2*rank_mod(subset) >= n+1
            total += comb(len(rows), n)
    return total


def costs(z):
    # Unit price, multiply costs by twelve to preserve exact arithmetic.
    gaps = sum((b-a)**3 for a,b in zip(z,z[1:]))
    if len(z)<2:
        return 0,0
    bmin = rmin = float('inf')
    for k in range(len(z)-1):
        for middle in combinations(z[1:-1],k):
            u = (z[0],)+middle+(z[-1],)
            h = [b-a for a,b in zip(u,u[1:])]
            excess = sum(x**3 for x in h)-gaps
            runs = 1+sum(a!=b for a,b in zip(h,h[1:]))
            bmin = min(bmin,excess+12*len(h))
            rmin = min(rmin,excess+12*runs)
    return bmin,rmin


def thinning_check():
    total = 0
    for k in range(2,11):
        for z in combinations(range(11),k):
            if any(b-a==c-b==d-c for a,b,c,d in combinations(z,4)):
                continue
            b,r = costs(z)
            assert b <= 2*r <= 2*b
            for split in range(1,k):
                left,right = costs(z[:split]), costs(z[split:])
                for x,y,a in zip(left,right,(b,r)):
                    assert abs(x+y-a) <= 8*12*2
            total += 1
    # The two deterministic local configurations from the strict comparison.
    e = Fraction(1,1000)
    assert 4*((4+2*e)**3-(4-2*e)**3)/12 < Fraction(1,2)
    for centers in [(4,8,12,16,20),(4,8,14,18,24)]:
        # Perturb guard windows to avoid spurious long exact progressions.
        z = (4+e,8,centers[2],centers[3],centers[4]-e)
        b,r = costs(z)
        if centers[2]==12:
            assert b-r>=6
        else:
            assert 2*r-b>=12
    return total


if __name__ == '__main__':
    print('Row subsets checked:',rank_check())
    print('Finite sets without a four-term progression checked:',thinning_check())
