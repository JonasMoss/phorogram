"""Split parent noise into ranges before integrating the CART payment layers."""
from argparse import ArgumentParser
from bisect import bisect_left
from functools import partial
from math import isqrt
from collar import WALLS, D
from parent import LOW, HIGH, END, B, N, U, K, UNIT, M, up, extend, integrate
from parent import bands, overlap, mid, improve, full_bound, finite
from shape import D as GROUPS

Q = 8                       # noise in steps of 1/Q
LEFT, RIGHT = 2*Q, 3*Q       # plus two unbounded tails
COUNT = LEFT+RIGHT+2
S = 2**16
LEVELS = [w*(S//D)*Q for w in WALLS]


def indices(num,den,lo,hi,v,w):
    """num/den bounds 1/p from above, v/w bounds 1/(1-p).
    Signal length in [lo,hi] in cell units. Last bin has no wall."""
    coeff = 4*num-7*den
    length = hi if coeff>=0 else lo
    a = isqrt(length**3*M*M//(16*N**3))+(coeff>=0)
    intercept = up(S*Q*coeff*a,8*M*den)
    positive = 1+isqrt(v*S*S//(16*w))
    return ([bisect_left(LEVELS,intercept+t*(S//4)) for t in range(-LEFT,1)]
            +[bisect_left(LEVELS,intercept+t*positive) for t in range(1,RIGHT+1)]
            +[len(WALLS)])


def children(i,j,prev,states,both):
    """Lower combined child costs, ordered from negative to positive noise."""
    k = i-j
    raw = prev[j]+min(prev[k],prev[k-1])
    long = LOW<=k<=HIGH
    short = both and LOW<=j<HIGH and 3*j>=i+1
    if not long and not short:
        return [raw]*COUNT
    if long:
        ids = indices(2*i,max(2*(k-1),i),k-1,k+1,i+1,j)
        one,two = states[k],states[k-1]
        values = [min(one[h],two[h]) for h in ids]
    else:
        values = [min(prev[k],prev[k-1])]*COUNT
    if short:
        ids = indices(i+1,j,j,j+1,2,1)
        row = states[j]
        return [x+row[h] for x,h in zip(values,ids)]
    return [x+prev[j] for x in values]


def floors(i,prev,states,both):
    scale = i**3*U
    top = 10*scale
    regions = [[top]*COUNT for _ in range(GROUPS//2)]
    for j in range(i//4,i//2+1):
        levels = children(i,j,prev,states,both)
        d = max(0,(i-2*(j+1))*GROUPS//i)
        regions[d] = list(map(min,regions[d],levels))
        top = min(top,levels[-1]+max(3*scale//4,4*i*j*(i-j)*U))
    # For nonpositive noise the child costs alone suffice. Above zero,
    # each bin contributes at least the smaller of gain and its left end squared.
    base = min(top,min(k+t*t*UNIT//(Q*Q)
                       for row in regions for t,k in enumerate(row[LEFT+1:])))
    assert min(row[LEFT] for row in regions)>=base
    assert 0 <= top-base <= scale
    return base,top-base,regions


def frontier(costs,base,scale):
    """Bins ordered outwards from zero. A later feasible bin dominates
    every earlier one. Store the first possible layer and radius bounds."""
    out = []
    for t,k in enumerate(costs):
        threshold = ((k-base)*Q**2+t*t*UNIT)*K*K//(scale*Q**2)
        if threshold>=K*K:
            continue
        limit = K if t==len(costs)-1 else min(K,1+isqrt(
            ((t+1)**2*UNIT*K*K-1)//(scale*Q**2)))
        # Keep only the last bin for a tied threshold. This comparison
        # precedes displacement rounding, even for the fractional last layer.
        while out and out[-1][0]>=threshold:
            out.pop()
        out.append((threshold,(k-base)*K*K//scale,limit))
    return out


def radii(i,base,cap,regions):
    """Outward-rounded witness and cap indices. The positive cap can
    exceed the current layer's index when its children cost less than base."""
    scale = i**3*U
    end = 1+isqrt((cap*K*K-1)//scale)
    assert 1 <= end <= K
    neg,pos = [1]*end,[1]*end
    s = 2*GROUPS**2
    best = [base+cap]*COUNT
    for d,row in enumerate(regions):
        if all(x>=y for x,y in zip(row,best)):
            continue
        best = list(map(min,best,row))
        for negative,costs in [(True,row[LEFT::-1]),(False,row[LEFT+1:])]:
            bins = frontier(costs,base,scale)
            for m,(threshold,delta,limit) in enumerate(bins):
                stop = end if m+1==len(bins) else min(end,isqrt(bins[m+1][0]))
                for n in range(isqrt(threshold),stop):
                    a = (n+1)**2-delta
                    if negative:
                        r = 1+isqrt((s-d*d)**2*min(a,limit**2)-1)//s
                        neg[n] = max(neg[n],r)
                    else:
                        r = 1+(isqrt(s*s*min(a,limit**2)-1)-K*d*d)//s
                        pos[n] = max(pos[n],r)
    return neg,pos


def price(i,prev,states,rows,both=True):
    base,cap,regions = floors(i,prev,states,both)
    if not cap:
        return [base]*(1+len(WALLS))
    neg,pos = radii(i,base,cap,regions)
    use = []
    first = K+1
    for t,(v,w) in enumerate(zip(neg,pos),1):
        if 12*i**3*t*t >= (9*i**3-7*(i+1)**3)*K**2:
            first = min(first,t)
            v = max(v,first)
        assert 1 <= v <= t and 1 <= w <= K
        use.append((rows[v-1][0],*rows[w-1][1:]))
    assert pos == sorted(pos)
    return integrate(i,base,cap,use)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--eight',action='store_true',help='also price the eight-cut score')
    parser.add_argument('--long-only',action='store_true',help='use only the longer child')
    args = parser.parse_args()
    data = [[] for _ in range(END)]
    for i in range(4,END):
        data[i] = extend(i,bands(i,K) if i<B else overlap(i))
    large = mid.credits(improve)
    method = partial(price,both=not args.long_only)
    result = full_bound(data,large,method)
    assert result >= (1034700 if args.long_only else 1041800)
    if args.eight:
        finite(data,large,refine=method)


if __name__ == "__main__":
    main()
