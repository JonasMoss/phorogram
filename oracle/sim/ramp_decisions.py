"""Measure exact-comparison bounds on a rationally screened ramp graph.
Run from oracle/ with python sim/ramp_decisions.py 1/5 7/12
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from typing import NamedTuple

from ramp_cert import screen


class Block(NamedTuple):
    start: tuple
    end: tuple
    min_bins: int
    max_bins: int
    max_free: int


def blocks(keep, n):
    """Split at vertices visited by all paths. Merge all count-zero sources."""
    source, sink = (0, 0), (n, n+1)
    adj = defaultdict(list)
    for j, b, path, a in keep:
        i = j-sum(path)
        u = (i, a) if i else source
        adj[u].append(((j,b),len(path),len(path)-int(a is not None)))
    order = sorted(set(adj) | {sink})
    # Counts of paths can be large but their bit lengths are polynomial.
    forward, backward = defaultdict(int), defaultdict(int)
    forward[source] = backward[sink] = 1
    for u in order:
        for v,_,_ in adj[u]:
            forward[v] += forward[u]
    for u in reversed(order):
        for v,_,_ in adj[u]:
            backward[u] += backward[v]
    if not forward[sink]:
        raise ValueError("screen has no complete path")
    start = source
    dp = {}
    for u in order:
        if not forward[u] or not backward[u]:
            continue
        if forward[u]*backward[u] == forward[sink]:
            if u != source:
                yield Block(start,u,*dp[u])
            start,dp = u,{u:(0,0,0)}
        low,high,budget = dp[u]
        for v,r,k in adj[u]:
            a,b,c = dp.get(v,(n+1,-1,-1))
            dp[v] = min(a,low+r),max(b,high+r),max(c,budget+k)


def profile(sample, bits=32):
    _,keep = screen(sample,bits)
    parts = list(blocks(keep,len(sample)))
    count_budget = max((b.max_free for b in parts if b.min_bins!=b.max_bins),default=0)
    return parts,count_budget,sum(b.max_free for b in parts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sample",nargs="+",type=F)
    parser.add_argument("--bits",type=int,default=32)
    args = parser.parse_args()
    parts,counts,loss = profile(args.sample,args.bits)
    for block in parts:
        print(block)
    print("Free parameters per path for count comparisons",counts)
    print("Free parameters per path for total loss",loss)
