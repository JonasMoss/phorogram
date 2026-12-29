"""Keep the parent's one-sided constraint on the longer signed child."""
from argparse import ArgumentParser
from bisect import bisect_left
from math import isqrt
from probe import adjusted
from collar import D, WALLS, column
from layers import assign, allocate, bands
from shape import COUNT as K, END, B, N, U, grid, overlap
from strip import M, P, mass, strip, up
from wedge import UNIT
import shape
import midpoint as mid
from barrier import improve

LOW = 5*N//2
HIGH = 7*N


def extend(i,rows,probes=False):
    """Attach the two linear-wall masses to each raw strip layer."""
    if not LOW <= i < HIGH:
        return rows
    a = grid.root((i+1)**3,16*N**3)
    lo = isqrt(i**3*M*M//(16*N**3))
    switch = up(1289*a,1000)
    cut = -(lo//2)
    rare = min(P,up(P*strip(-switch,cut)[1],mass(cut))) if mass(cut) else P
    out = []
    for j,(neg,pos,denom) in enumerate(rows,1):
        r = up(a*j,K)
        if 1000*r <= 732*a:
            w = up(866*(1000*r+134*a),10**6)
        else:
            w = up((a+r)**2,4*a)
        low = column(-up(r*D,M))
        high = column(up(w*D,M))
        high = adjusted(a,M,w,high) if probes else [u for _,u in high]
        loss = rare if 12*i**3*j*j >= (9*i**3-7*(i+1)**3)*K**2 else 0
        out.append(((neg,low,loss),(pos,high),denom))
    return out


def wall(i,j,t):
    """Upper slope index with parent noise at most t/4."""
    k = i-j
    den = max(k-1,i//2)
    num = 4*i-7*den
    # Child is in cell k-1 or k. Round signal according to the sign.
    a2 = (k+(1 if num>=0 else -1))**3*M*M//(16*N**3)
    a = isqrt(a2)+(num>=0)
    slope = 1+isqrt((t*D)**2*(i+1)//(256*j))
    return bisect_left(WALLS,slope+up(D*num*a,8*den*M))


def floors(i,prev,states,t):
    """Use the state-specific floor below threshold. The raw floor
    plus min(gain,threshold²) covers the escape above threshold."""
    scale = i**3*U
    b0 = b1 = 10*scale
    region = [b0]*(shape.D//2)
    for j in range(i//4,i//2+1):
        k = i-j
        idx = wall(i,j,t)
        raw = prev[j]+min(prev[k],prev[k-1])
        kids = prev[j]+min(states[k][idx],states[k-1][idx])
        d = max(0,(i-2*(j+1))*shape.D//i)
        region[d] = min(region[d],kids)
        b0 = min(b0,kids)
        b1 = min(b1,raw+max(3*scale//4,4*i*j*(i-j)*U),raw+t*t*UNIT//16)
    groups = []
    best = b1
    for d,level in enumerate(region):
        if level<best:
            best = level
            groups.append((d,(level-b0)*K*K//scale))
    return b0,b1-b0,groups


def prices(i,f,rows):
    """The last entry is the unrestricted value. Smaller slopes
    may also take the complete price for any larger slope."""
    base,cap,groups = f
    scale = i**3*U
    end = isqrt((cap*K*K-1)//scale)+1
    assert 1 <= end <= K
    rows = rows[:end]
    return integrate(i,base,cap,shape.tighten(i,groups,rows),rows)


def integrate(i,base,cap,use,plain=None,*,walls=range(len(WALLS))):
    """Price the requested increasing wall indices, followed by the free state."""
    scale = i**3*U
    end = len(use)
    assert 1 <= end <= K and (end-1)**2*scale < cap*K*K <= end**2*scale
    def cost(rates):
        total = sum((2*j+1)*v for j,v in enumerate(rates[:-1]))*scale
        total += rates[-1]*(cap*K*K-(end-1)**2*scale)
        return base+total//(P*K*K)
    if not LOW <= i < HIGH:
        value = cost(allocate(use))
        if plain is not None:
            value = max(value,cost(allocate(plain)))
        return [value]*(1+len(walls))

    def free(table):
        return cost(allocate([(n[0],p[0],den) for n,p,den in table]))
    out = [free(use)]
    if plain is not None:
        out[0] = max(out[0],free(plain))
    for h in reversed(walls):
        def coefficient(j,k):
            neg,low,loss = use[j][0]
            pos,high = use[k][1]
            standard = (neg+pos)*P//use[k][2]
            bound = low[h][0]*P//high[h]-loss
            return min(P,max(standard,bound))
        out.append(max(out[-1],cost(assign(end,coefficient))))
    return out[::-1]


def update(prev,data,large,full=False,threshold=5,trace=None,refine=None,tighten=None,pin=None):
    prev,states = prev
    start = 4 if full else mid.CUTOFF+1
    row = prev if full else prev[:start]+[0]*(mid.SIZE-start)
    # Full pruning reuses shorter lengths in this row. At finite depth
    # both plain and wall prices must refer to the preceding row.
    outgoing = states if full else initial_states(row)
    lower = [min(a,b) for a,b in zip([0]+prev,prev)]
    for i in range(start,mid.SIZE):
        if i<END:
            options = prices(i,shape.floors(i,prev),data[i])
            base = options[-1]
            if i*3>=4*LOW and i<=2*HIGH and threshold:
                f = floors(i,prev,states,threshold)
                if f[1]>0:
                    alt = prices(i,f,data[i])
                    options = list(map(max,options,alt))
            if refine is not None and i*3>=4*LOW:
                extra = refine(i,prev,states,data[i])
                options = list(map(max,options,extra))
            if tighten is not None and LOW<=i<HIGH:
                options = tighten(i,prev,options)
            if pin is not None:
                options = pin(i,prev,states,options)
            if trace and not i%96:
                print(i/N,*(round(x/UNIT,5) for x in
                      [base,options[-1]-base,options[5]-options[-1]]),file=trace,flush=True)
            outgoing[i] = options
            row[i] = options[-1]
        if i>=B:
            midprice = mid.advance(i,prev,lower,large[i//N])
            row[i] = max(row[i],midprice)
            if i<END:
                outgoing[i] = [max(v,midprice) for v in outgoing[i]]
        if full:
            lower[i] = min(row[i-1],row[i])
    return row,outgoing


def initial_states(row):
    return [[v]*(1+len(WALLS)) for v in row[:END]]


def full_bound(data,large,refine=None,minimum=948200,tighten=None,offset=259,pin=None,after=None):
    row = [0]*mid.SIZE
    full,_ = update((row,initial_states(row)),data,large,True,5,refine=refine,tighten=tighten,pin=pin)
    assert mid.stats(full,3*N,mid.SIZE)[0] >= minimum
    for start in (3*N,24*N):
        print("full from cell",start,mid.stats(full,start,mid.SIZE),flush=True)
    result = mid.stats([v+offset*UNIT//1000 for v in full],24*N,mid.SIZE)
    print("full with offset",result,flush=True)
    assert large[96][0][0] >= up(offset*UNIT,1000)
    if after is not None:
        after(full,large)
    return result[0]


def finite(data,large,threshold=5,refine=None):
    row = [4*i**3*U//3 if i<mid.CUTOFF else 0 for i in range(mid.SIZE)]
    states = initial_states(row)
    for depth in range(1,9):
        row,states = update((row,states),data,large,threshold=threshold,refine=refine)
        result = mid.stats(row,32*N,mid.SIZE)
        fixed = grid.normalized(33*N,row[33*N])
        print("depth",depth,result,"at 33",fixed,flush=True)
    return result[0],fixed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--eight',action='store_true',help='also price the eight-cut score')
    parser.add_argument('--probes',action='store_true',help='add the four interior tests')
    args = parser.parse_args()
    data = [[] for _ in range(END)]
    for i in range(4,END):
        raw = bands(i,K) if i<B else overlap(i)
        data[i] = extend(i,raw,args.probes)
    large = mid.credits(improve)
    result = full_bound(data,large)
    assert result >= 1021400
    if args.eight:
        uniform,fixed = finite(data,large)
        if not args.probes:
            assert uniform >= 683600 and fixed >= 842000


if __name__ == "__main__":
    main()
