"""Finite-difference certificate of exact composition for the ramp oracle.

Inputs are rational centres in (0,1). A radius covers uncertainty in each
observation. None means inconclusive, including possible ties.
"""
import argparse
from fractions import Fraction as F
from typing import NamedTuple

from ramp_cert import solve


class Certificate(NamedTuple):
    composition: tuple
    gap_at_centre: F
    step: F
    radius: F


def parameters(n, extra=0):
    if n < 1 or extra < 0:
        raise ValueError("positive sample size and nonnegative extra bits required")
    a = F(1,10000*n**9)
    C, L = 4096*n**5, 256*n**3
    s = a/(8*C*2**extra)
    e = a*s/16
    return s,e,e/(16*L)


def check(sample, extra=0, radius=0):
    x = sorted(map(F,sample))
    n = len(x)
    s,e,limit = parameters(n,extra)
    radius = F(radius)
    if radius < 0 or radius > limit:
        raise ValueError("radius must be between zero and the precision limit")
    if any(v-u <= s for u,v in zip([0]+x,x+[1])):
        return None
    bits = (8*e.denominator).bit_length()
    tol = F(1,2**bits)
    upper,path = solve(x,bits)
    for i in range(n):
        lower_difference = -2*upper-2*tol
        for delta in (-s,s):
            y = x.copy()
            y[i] += delta
            lower_difference += solve(y,bits)[0]
        if lower_difference <= -8*e:
            return None
    return Certificate(tuple(k for _,_,k in path), e, s, radius)


def adaptive(n, read, max_rounds=None):
    """read(bits) supplies n rational approximations, each within 2**-bits.
    Use a finite round limit on potentially tied or repeated inputs.
    """
    extra = 0
    while max_rounds is None or extra < max_rounds:
        _,_,limit = parameters(n,extra)
        bits = limit.denominator.bit_length()
        sample = list(read(bits))
        if len(sample) != n:
            raise ValueError("wrong number of observations")
        result = check(sample,extra,F(1,2**bits))
        if result is not None:
            return result
        extra += 1
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sample",nargs="+",type=F)
    parser.add_argument("--extra",type=int,default=0)
    parser.add_argument("--radius",type=F,default=0)
    args = parser.parse_args()
    result = check(args.sample,args.extra,args.radius)
    if result is None:
        print("Inconclusive")
    else:
        print("Certified composition",result.composition)
        print("Exact common count",len(result.composition))
        print("Composition gap at centre exceeds",result.gap_at_centre)
        print("Certified input radius",result.radius)
