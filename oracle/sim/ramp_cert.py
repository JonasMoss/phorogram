"""Ramp oracle. Fractions as input. --bits b certifies excess loss <= 2^-b.
Exact mode requires z3-solver and can be expensive even on small samples.
"""
import argparse
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt


def search(x, j, B, exhaustive):
    """x contains rational enclosures with sentinels. Paths read right to left."""
    n = len(x)-2
    if exhaustive:
        def visit(r, path):
            for k in range(1, r+1):
                yield path+(k,)
                yield from visit(r-k, path+(k,))
        yield from visit(j, ())
        return
    D = 16*n*n
    scale = 1 << (512*n*D).bit_length()
    # Use the upper endpoint of B, lower/upper enclosures of the gap.
    lo = [int(a*scale) for a,b in x]
    hi = [-int(-b*scale//1) for a,b in x]
    top = -int(-B[1]*scale//1)

    def trace(cell):
        # Keep the two failure directions distinct. A failure on each
        # side of the allowed interval can hide a success in the middle.
        s, offset = 0, 0
        decisions = bytearray()
        for r in range(1,j+1):
            v = cell-32*n*(s+r)
            if v < 16:
                break
            width = isqrt((4*(r-s)*scale)**2//v)
            y = top-offset-width
            if y < lo[j-r]:
                decisions.append(0)
            elif (y-hi[j-r+1]-scale//(64*D))*v > scale:
                decisions.append(2)
            else:
                decisions.append(1)
                offset += width
                s = r
        return decisions

    # For a fixed prefix, y increases with cell and the upper threshold
    # decreases. Equal endpoint traces certify every cell in between.
    # Traverse left to right to preserve the deterministic tie order.
    def blocks(left, right, first, last):
        if first == last:
            yield first
        elif right == left+1:
            yield first
            yield last
        else:
            mid = (left+right)//2
            yield from blocks(left, mid, first, trace(mid))
            yield from blocks(mid+1, right, trace(mid+1), last)

    seen = set()
    left, right = 32*n+16, 27*D
    for decisions in blocks(left, right, trace(left), trace(right)):
        path, s = (), 0
        for r, decision in enumerate(decisions, 1):
            if decision == 1:
                path += (r-s,)
                if path not in seen:
                    seen.add(path)
                    yield path
                s = r


def bounded_widths(p, c, length, scale, n):
    """Evaluate the rounded widths using a common dyadic denominator."""
    if len(p) == 1:
        return [length]
    # For a trial z, the squared width in ticks is A / (B*n²*z + C).
    # Clear the rational denominators just once, outside the search.
    terms = []
    for mass, offset in zip(p,c):
        num = (n*scale*mass)**2
        shift = n*n*(c[-1]-offset)
        terms.append((num.numerator*shift.denominator,
                      num.denominator*shift.denominator,
                      num.denominator*shift.numerator))
    target = length*scale
    floor = target.numerator//target.denominator
    ceil = -(-target.numerator//target.denominator)
    low, high, den = 1, 25*n*n, 1
    while True:
        # The endpoints of the bracket are low/(n² den), high/(n² den).
        mid = low+high
        twice = 2*den
        ticks = [isqrt(a*twice//(b*mid+d*twice)) for a,b,d in terms]
        total = sum(ticks)
        if (total <= floor and ceil <= total+n) or (high-low)*n*scale <= den:
            return [F(w,scale) for w in ticks]
        if total > floor:
            low, high = mid, 2*high
        else:
            low, high = 2*low, mid
        den = twice


def exact_widths(p,c,length):
    import z3
    from z3.z3num import Numeral as N
    if len(p)==1:
        return [length]
    solver = z3.SolverFor("QF_NRA")
    z = z3.Real("z")
    ws = z3.RealVector("w",len(p))
    solver.add(z>0, sum(ws)==z3.ArithRef(length.as_ast(), length.ctx))
    for w,m,a in zip(ws,p,c):
        solver.add(w>0, w*w*(z+z3.RealVal(c[-1]-a))==z3.RealVal(m*m))
    status = solver.check()
    if status != z3.sat:
        raise ArithmeticError(f"expected the unique positive root, got {status}")
    model = solver.model()
    return [N(model[w]) for w in ws]


def solve(sample, bits=None, exhaustive=False, _edges=None):
    """Return (loss, min count, max count, short witness, long witness).
    In bounded mode return (upper bound, witness) only.
    """
    n = len(sample)
    exact = bits is None
    if exact:
        from z3.z3num import Numeral as N
        def number(a):
            return a if isinstance(a,N) else N(str(a))
        def interval(a):
            if a.is_rational():
                return (a.as_fraction(),)*2
            d = (16384*n*n).bit_length()
            return a.lower(d).as_fraction(), a.upper(d).as_fraction()
    else:
        if bits < 0:
            raise ValueError("negative precision")
        number = F
        scale = (1 << bits)*4096*n*n
        def interval(a):
            return a,a
    x = [number(0),*sorted(map(number,sample)),number(1)]
    if not n or any(a>=b for a,b in zip(x,x[1:])):
        raise ValueError("need distinct observations in (0,1)")
    boxes = list(map(interval,x))
    keep = None
    if exact and not exhaustive and all(v.is_rational() for v in x):
        keep = set(screen([v.as_fraction() for v in x[1:-1]], 32)[1])
    start = (number(0),0,0,(),())
    dp = {(0,0):start,(0,1):start}
    for j in range(1,n+1):
        for b in ((j,j+1) if j<n else (n+1,)):
            best = None
            for path in search(boxes,j,boxes[b],exhaustive):
                i = j-sum(path)
                p = [F(k,n) for k in path]
                c = [F(2*(2*r-k),n) for r,k in zip(accumulate(path),path)]
                for a in ((0,1,None) if i==0 else (i,i+1)):
                    key = (j,b,path,a)
                    if keep is not None and key not in keep:
                        continue
                    if a is None:
                        prev = start
                        squares = [m*m/(F(4*j,n)-v) for m,v in zip(p,c)]
                        if exact:
                            widths = [number(u).root(2) for u in squares]
                        else:
                            widths = [F(isqrt(u.numerator*scale**2//u.denominator),scale)
                                      for u in squares]
                    else:
                        if a>=b or (i,a) not in dp:
                            continue
                        prev = dp[i,a]
                        length = x[b]-x[a]
                        if exact:
                            widths = exact_widths(p,c,length)
                        else:
                            widths = bounded_widths(p,c,length,scale,n)
                    cost, low, high, short, long = prev
                    bins, r, t, raw = [], j, x[b], x[b]
                    for k,m,w in zip(path,p,widths):
                        r -= k
                        raw = raw-w
                        u = raw
                        if not exact:
                            u = x[a] if r==i and a is not None else max(x[r], min(x[r+1],raw))
                        if not x[r]<=u<=x[r+1] or u>=t:
                            break
                        mass = number(m)
                        cost = cost+mass*mass/(t-u)-2*mass*(u+t)
                        bins.append((u,t,k))
                        t = u
                    else:
                        if _edges is not None:
                            _edges.append((key,prev[0],cost-prev[0],tuple(reversed(bins))))
                        edge = tuple(reversed(bins))
                        if best is None or cost<best:
                            best, lo, hi = cost,n+1,-1
                        if cost==best:
                            if low+len(path)<lo:
                                lo,P = low+len(path),short+edge
                            if high+len(path)>hi:
                                hi,Q = high+len(path),long+edge
            if best is not None:
                dp[j,b] = best,lo,hi,P,Q
    value,lo,hi,P,Q = dp[n,n+1]
    loss = value+number(F(4,3))
    return (loss,lo,hi,P,Q) if exact else (loss,P)


def screen(sample, bits):
    """Enclose all optimal paths by bounding the cheapest path through each edge."""
    edges = []
    upper, witness = solve(sample, bits, _edges=edges)
    n = len(sample)
    limit = upper-F(4,3)+F(1,2**bits)
    tail = {(n,n+1):F(0)}
    keep = {}
    for key, prefix, weight, bins in reversed(edges):
        j,b,path,a = key
        if (j,b) not in tail:
            continue
        suffix = weight+tail[j,b]
        left = (j-sum(path), 0 if a is None else a)
        tail[left] = min(suffix,tail.get(left,suffix))
        if prefix+suffix <= limit:
            keep[key] = bins
    return (upper,witness),keep


def certify(sample, bits):
    """Return loss bounds, feasible witness, count range and, when forced,
    the common exact composition with enclosures of occupied left endpoints.
    """
    (upper,witness),keep = screen(sample,bits)
    n = len(sample)
    paths = {(0,0):(0,0,(),()), (0,1):(0,0,(),())}
    margin = F(1,1024*n*2**bits)
    cuts = {}
    for j,b,path,a in reversed(keep):
        i = j-sum(path)
        left = (i,0 if a is None else a)
        if left not in paths:
            continue
        lo,hi,first,last = paths[left]
        extension = path[::-1]
        new = lo+len(path),hi+len(path),first+extension,last+extension
        if (j,b) in paths:
            prev = paths[j,b]
            new = tuple(op(old,v) for op,old,v in zip((min,max,min,max),prev,new))
        paths[j,b] = new
        for u,_,k in keep[j,b,path,a]:
            lower,higher = cuts.get(i,(1,0))
            cuts[i] = max(0,min(lower,u-margin)), min(1,max(higher,u+margin))
            i += k
    lo,hi,first,last = paths[n,n+1]
    common = first if first==last else None
    bounds = tuple(cuts[i] for i in accumulate((0,)+first[:-1])) if common else None
    return (max(0,upper-F(1,2**bits)),upper),witness,(lo,hi),common,bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sample", nargs="*",type=F)
    parser.add_argument("--bits",type=int)
    args = parser.parse_args()
    sample = args.sample or [F(1,4),F(3,4)]
    if args.bits is None:
        result = solve(sample)
        print("loss",result[0].sexpr(),"counts",*result[1:3])
        for label,path in zip(("P-","P+"), result[3:]):
            print(label,[(u.sexpr(),v.sexpr(),k) for u,v,k in path])
    else:
        interval,path,counts,composition,bounds = certify(sample,args.bits)
        print("loss interval",*interval)
        print("outer bounds on optimal counts",*counts)
        if composition:
            print("certified composition",composition)
            print("optimal left endpoints",[(str(l),str(r)) for l,r in bounds])
        print("bins",[(str(a),str(b),k) for a,b,k in path])


if __name__ == "__main__":
    main()
