"""Two endpoint lines in the unrestricted 82-range CART recursion.

Run python3 -B paired_ranges.py. See cart-propagation.md, section 9.
The state depends on the exterior signed split only. In particular neither
the negative peak nor a short-node stopping rule selects a child state.
"""
from math import isqrt

import numpy as np

import propagate_long as root
import ranges as r
import shape

Q = 16
BINS = 5*Q+2
FREE = len(r.WALLS)
DIM = FREE+1
S = 1 << 16
LEVELS = np.array(r.WALLS,dtype=np.int64)*S
LOWER = np.arange(-2*Q,3*Q+1,dtype=np.int64)
assert r.D % (2*Q) == 0 and r.UNIT % Q**2 == 0
assert r.HIGH == r.B and 10*r.HIGH**3*r.U < 2**63


def roots(lo,hi):
    """Bounds in units of 1/S for sqrt(p) with rational endpoints."""
    a,b = lo
    c,d = hi
    return isqrt(a*S*S//b),1+isqrt((c*S*S-1)//d)


def remote(lo,hi):
    """Upper slope indices for sqrt(p) H - sqrt(1-p) z/2.

    H is in units 1/r.D. The first bin has no finite lower noise
    endpoint. The last row corresponds to no incoming constraint.
    """
    a,b = lo
    c,d = hi
    low,high = roots(lo,hi)
    left,right = roots((d-c,d),(b-a,b))
    h = np.asarray(r.WALLS,dtype=np.int64)
    inherited = h*np.where(h<0,low,high)
    shift = LOWER*(r.D//(2*Q))*np.where(LOWER<0,right,left)
    out = np.full((DIM,BINS),FREE,dtype=np.intp)
    out[:FREE,1:] = np.searchsorted(LEVELS,inherited[:,None]-shift)
    return out


def children(i,j,table):
    """Two arrays indexed by the incoming end and the same noise bin."""
    k = i-j
    lo = (j,i+1) if 4*j>=i+1 else (1,4)
    hi = (j+1,i) if 2*(j+1)<=i else (1,2)
    a,b = lo
    c,d = hi
    # Use exactly the single-line envelopes for the new cut.
    if 3*j>=i+1:
        cut = r.indices(i+1,j,j,j+1,2,1,Q)
    else:
        cut = [FREE]*BINS
    short = table[j][remote(lo,hi),cut]
    cut = r.indices(2*i,max(2*(k-1),i),k-1,k+1,i+1,j,Q)
    old = remote((d-c,d),(b-a,b))
    long = np.minimum(table[k][old,cut],table[k-1][old,cut])
    return short,long


def grouped(i,table):
    """Minimize over splits and orientations *after* adding siblings.

    The last axis stays aligned throughout. A separate minimum in each
    child would let the siblings use incompatible locations or noise.
    """
    groups = [[] for _ in range(r.GROUPS//2)]
    for j in range(i//4,i//2+1):
        d = max(0,(i-2*(j+1))*r.GROUPS//i)
        groups[d].append(j)
    out = np.full((len(groups),DIM,DIM,BINS),10*i**3*r.U,dtype=np.int64)
    for d,js in enumerate(groups):
        if not js:
            continue
        left,right = map(np.stack,zip(*(children(i,j,table) for j in js)))
        sums = (left[:,:,None,:]+right[:,None,:,:]).min(axis=0)
        out[d] = np.minimum(sums,sums.swapaxes(0,1))
    return out


def bounds(i,top,regions):
    """A common floor for all signed ranges, with the original gain cap.

    The two slopes move in opposite directions. Check every nonpositive
    range without a noise bonus, including the unbounded left tail.
    """
    least = min(min(row[:2*Q+1]) for row in regions)
    positive = min(v+t*t*r.UNIT//Q**2 for row in regions
                   for t,v in enumerate(row[2*Q+1:]))
    base = min(top,least,positive)
    assert 0 <= top-base <= i**3*r.U
    return base,top-base,regions


def relax(values):
    """Allow either line to be weakened before looking at the node."""
    v = np.maximum.accumulate(values[::-1],axis=0)[::-1]
    v = np.maximum.accumulate(v[:,::-1],axis=1)[:,::-1]
    assert np.array_equal(v,v.T)
    assert (v[:-1]>=v[1:]).all() and (v[:,:-1]>=v[:,1:]).all()
    return v


class Paired:
    """Keep both lines in [2.5,7). Return the one-line margin to parent.update."""
    def __init__(self,data):
        self.data = data
        self.table = np.zeros((r.HIGH,DIM,DIM),dtype=np.int64)
        self.next_cell = r.LOW
        self.pair_gains = 0

    def __call__(self,i,prev,options):
        assert self.next_cell == i < r.HIGH
        self.next_cell += 1
        if i==r.LOW:
            self.table[:i] = np.array(prev[:i],dtype=np.int64)[:,None,None]
        peak = root.peak_price(i,prev) if i<17*r.N//4 else None
        # At smaller lengths no child reaches the first stored length cell.
        regions = None
        if 3*i>=4*r.LOW:
            regions = grouped(i,self.table)
            b,c,_ = shape.floors(i,prev)
            top = b+c
        values = np.empty((DIM,DIM),dtype=np.int64)
        for h in range(DIM):
            for k in range(h,DIM):
                value = options[h]
                if peak is not None:
                    value = max(value,peak(root.SLOPES[h],root.SLOPES[k]))
                if regions is not None and h!=FREE:
                    # Use the stronger endpoint for the layer comparison.
                    # Both restrictions still constrain the child states.
                    f = bounds(i,top,regions[:,h,k,:].tolist())
                    price = r.price_regions(i,self.data[i],f,Q,walls=(h,))[0]
                    value = max(value,price)
                assert 0 <= value <= 4*i**3*r.U//3
                values[h,k] = values[k,h] = value
        self.table[i] = relax(values)
        margin = self.table[i,:,FREE]
        # Compare two lines with the better one-line estimate at fixed children.
        singles = np.maximum(margin[:,None],margin[None,:])
        self.pair_gains += int(np.triu(self.table[i]>singles).sum())
        if i+1 == r.HIGH:
            print("strict two-line improvements over either single line",self.pair_gains,flush=True)
        return margin.tolist()


if __name__=='__main__':
    root.main(Paired)
