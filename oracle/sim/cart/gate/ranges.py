"""Split parent noise into ranges before integrating the CART payment layers."""
from argparse import ArgumentParser
from bisect import bisect_left
from functools import cache, partial
from math import isqrt
from collar import WALLS, D
from parent import LOW, HIGH, END, B, N, U, K, UNIT, M, up, extend, integrate
from parent import bands, overlap, mid, improve, full_bound, finite
from shape import D as GROUPS

Q = 8                       # noise in steps of 1/Q
S = 2**16


@cache
def wall_levels(q):
    return [w*(S//D)*q for w in WALLS]


def indices(num,den,lo,hi,v,w,q=Q):
    """num/den bounds 1/p from above, v/w bounds 1/(1-p).
    Signal length in [lo,hi] in cell units. Last bin has no wall."""
    table = wall_levels(q)
    coeff = 4*num-7*den
    length = hi if coeff>=0 else lo
    a = isqrt(length**3*M*M//(16*N**3))+(coeff>=0)
    intercept = up(S*q*coeff*a,8*M*den)
    positive = 1+isqrt(v*S*S//(16*w))
    return ([bisect_left(table,intercept+t*(S//4)) for t in range(-2*q,1)]
            +[bisect_left(table,intercept+t*positive) for t in range(1,3*q+1)]
            +[len(WALLS)])


def children(i,j,prev,states,both,q=Q):
    """Lower combined child costs, ordered from negative to positive noise."""
    k = i-j
    raw = prev[j]+min(prev[k],prev[k-1])
    long = LOW<=k<=HIGH
    short = both and LOW<=j<HIGH and 3*j>=i+1
    if not long and not short:
        return [raw]*(5*q+2)
    if long:
        ids = indices(2*i,max(2*(k-1),i),k-1,k+1,i+1,j,q)
        one,two = states[k],states[k-1]
        values = [min(one[h],two[h]) for h in ids]
    else:
        values = [min(prev[k],prev[k-1])]*(5*q+2)
    if short:
        ids = indices(i+1,j,j,j+1,2,1,q)
        row = states[j]
        return [x+row[h] for x,h in zip(values,ids)]
    return [x+prev[j] for x in values]


def floors(i,prev,states,both,q=Q):
    scale = i**3*U
    top = 10*scale
    regions = [[top]*(5*q+2) for _ in range(GROUPS//2)]
    for j in range(i//4,i//2+1):
        levels = children(i,j,prev,states,both,q)
        d = max(0,(i-2*(j+1))*GROUPS//i)
        regions[d] = list(map(min,regions[d],levels))
        top = min(top,levels[-1]+max(3*scale//4,4*i*j*(i-j)*U))
    # For nonpositive noise the child costs alone suffice. Above zero,
    # each bin contributes at least the smaller of gain and its left end squared.
    base = min(top,min(k+t*t*UNIT//(q*q)
                       for row in regions for t,k in enumerate(row[2*q+1:])))
    assert min(row[2*q] for row in regions)>=base
    assert 0 <= top-base <= scale
    return base,top-base,regions


def frontier(costs,base,scale,q):
    """Bins ordered outwards from zero. A later feasible bin dominates
    every earlier one. Store the first possible layer and radius bounds."""
    out = []
    for t,k in enumerate(costs):
        threshold = ((k-base)*q**2+t*t*UNIT)*K*K//(scale*q**2)
        if threshold>=K*K:
            continue
        limit = K if t==len(costs)-1 else min(K,1+isqrt(
            ((t+1)**2*UNIT*K*K-1)//(scale*q**2)))
        # Keep only the last bin for a tied threshold. This comparison
        # precedes displacement rounding, even for the fractional last layer.
        while out and out[-1][0]>=threshold:
            out.pop()
        out.append((threshold,(k-base)*K*K//scale,limit))
    return out


def radii(i,base,cap,regions,q=Q):
    """Outward-rounded witness and cap indices. The positive cap can
    exceed the current layer's index when its children cost less than base."""
    scale = i**3*U
    end = 1+isqrt((cap*K*K-1)//scale)
    assert 1 <= end <= K
    neg,pos = [1]*end,[1]*end
    s = 2*GROUPS**2
    best = [base+cap]*(5*q+2)
    for d,row in enumerate(regions):
        if all(x>=y for x,y in zip(row,best)):
            continue
        best = list(map(min,best,row))
        for negative,costs in [(True,row[2*q::-1]),(False,row[2*q+1:])]:
            bins = frontier(costs,base,scale,q)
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


def price(i,prev,states,rows,both=True,q=Q):
    return price_regions(i,rows,floors(i,prev,states,both,q),q)


def price_regions(i,rows,bounds,q,walls=range(len(WALLS))):
    """Price a floor and grouped child sums before observing the winning range."""
    base,cap,regions = bounds
    if not cap:
        return [base]*(1+len(walls))
    neg,pos = radii(i,base,cap,regions,q)
    use = []
    first = K+1
    for t,(v,w) in enumerate(zip(neg,pos),1):
        if 12*i**3*t*t >= (9*i**3-7*(i+1)**3)*K**2:
            first = min(first,t)
            v = max(v,first)
        assert 1 <= v <= t and 1 <= w <= K
        use.append((rows[v-1][0],*rows[w-1][1:]))
    assert pos == sorted(pos)
    return integrate(i,base,cap,use,walls=walls)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--eight',action='store_true',help='also price the eight-cut score')
    parser.add_argument('--long-only',action='store_true',help='use only the longer child')
    parser.add_argument('--steps',type=int,choices=(4,8,16),default=Q,
                        help='noise steps per unit (default 8)')
    args = parser.parse_args()
    data = [[] for _ in range(END)]
    for i in range(4,END):
        data[i] = extend(i,bands(i,K) if i<B else overlap(i))
    large = mid.credits(improve)
    method = partial(price,both=not args.long_only,q=args.steps)
    minimum = 956000 if args.steps==16 and not args.long_only else 948200
    result = full_bound(data,large,method,minimum)
    if not args.long_only:
        assert result >= {4:1041500,8:1041800,16:1042000}[args.steps]
    elif args.steps==8:
        assert result >= 1034700
    if args.eight:
        uniform,fixed = finite(data,large,refine=method)
        if args.steps==8:
            at_all,at33 = (705700,867600) if args.long_only else (710700,871200)
            assert uniform>=at_all and fixed>=at33


if __name__ == "__main__":
    main()
