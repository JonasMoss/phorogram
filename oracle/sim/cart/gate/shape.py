"""Use both child table values to narrow the layer tests. See cart-shape.md."""
from math import isqrt
import midpoint
from barrier import improve
from layers import allocate, bands
from strip import P, mass, up
from wedge import B, N, U, grid, upper_mass

COUNT = 256
D = 32
END = 12*N


def overlap(i):
    """Use only the low maximum witness outside the small-node table."""
    a = grid.root((i+1)**3,16*N**3)
    out = []
    for j in range(1,COUNT+1):
        r = up(a*j,COUNT)
        w = r+up(134*(a-r),1000)
        safe = 12*i**3*j*j < (9*i**3-7*(i+1)**3)*COUNT**2
        out.append((mass(-r) if safe else 0,0,upper_mass(w)))
    return out


def floors(i,prev):
    """Group child pairs by a lower bound d/D on displacement."""
    scale = i**3*U
    b0 = b1 = 10*scale
    region = [b0]*(D//2)
    for j in range(i//4,i//2+1):
        kids = prev[j]+min(prev[i-j],prev[i-j-1])
        # The shorter child length is below (j+1)/N, the parent at least i/N.
        d = max(0,(i-2*(j+1))*D//i)
        region[d] = min(region[d],kids)
        b0 = min(b0,kids)
        b1 = min(b1,kids+max(3*scale//4,4*i*j*(i-j)*U))
    # A smaller displacement with no higher floor dominates.
    groups = []
    best = b1
    for d,level in enumerate(region):
        if level < best:
            best = level
            groups.append((d,(level-b0)*COUNT**2//scale))
    assert 3*scale//4 <= b1-b0 <= scale and groups
    return b0,b1-b0,groups


def tighten(i,groups,rows):
    """Lower witness radius and upper cap radius can be different."""
    pairs = []
    first = COUNT+1
    s = 2*D**2
    last_v = last_w = 0
    for j in range(1,len(rows)+1):
        if 12*i**3*j*j >= (9*i**3-7*(i+1)**3)*COUNT**2:
            first = min(first,j)
        v = w = 1
        for d,cost in groups:
            n = j*j-cost
            if n <= 0:
                continue
            # ceil((1-d²/s)*sqrt(n)), ceil(sqrt(n)-COUNT*d²/s)
            v = max(v,1+isqrt(n*(s-d*d)**2-1)//s)
            w = max(w,1+(isqrt(n*s*s-1)-COUNT*d*d)//s)
        # Retain the switch enlargement whenever layer j needs it.
        if j >= first:
            v = max(v,first)
        assert last_v <= v <= j and last_w <= w <= j
        last_v,last_w = v,w
        pairs.append((rows[v-1][0],*rows[w-1][1:]))
    return pairs


def advance(i,prev,rows):
    base,cap,groups = floors(i,prev)
    scale = i**3*U
    end = isqrt((cap*COUNT**2-1)//scale)+1
    assert 1 <= end <= COUNT
    rows = rows[:end]

    def credit(table):
        rates = allocate(table)
        total = sum((2*j+1)*v for j,v in enumerate(rates[:-1]))*scale
        total += rates[-1]*(cap*COUNT**2-(end-1)**2*scale)
        return total//(P*COUNT**2)

    return base+max(credit(rows),credit(tighten(i,groups,rows)))


if __name__ == "__main__":
    data = [[] for _ in range(END)]
    for i in range(4,END):
        data[i] = bands(i,COUNT) if i<B else overlap(i)
    full, shifted, uniform, fixed = midpoint.run(data,improve,259,advance)
    assert full >= 973000 and shifted >= 1001600
    assert uniform >= 658900 and fixed >= 812000
