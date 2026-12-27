"""Midpoint and off-center lower sums for signed CART. See cart-midpoint.md."""
from math import isqrt
from operator import add
from strip import M, N as HEIGHT, PHI, P, up, mass
from wedge import N, K, U, B, UNIT, SIZE, CUTOFF, extrema, upper_mass, grid, stats


D = 64     # displacement y = 2 |p-1/2| in units of 1/D
J = 64     # noise layer radius in units of 1/J
Q = 128    # midpoint quadrature in units of 1/Q
END = 6*Q
S = 10**6  # square root scale


def ceilroot(a,b):
    return isqrt(a//b)+1


def normal():
    """Lower density and lower sums from zero and to infinity."""
    assert M*HEIGHT % Q == M % J == Q % J == 0
    density = [3989*PHI[i*(M*HEIGHT//Q)]//10000 for i in range(END+1)]
    lower = [0]
    for value in density[1:]:
        lower.append(lower[-1]+value)
    return density,lower


DENSITY, INTEGRAL = normal()


def cdf(j):
    """Upper Phi(j/J)."""
    return P-(INTEGRAL[-1]-INTEGRAL[j*Q//J])//Q


def central(d):
    """Lower probability all standardized noise on y <= d/D is below
    -j/J, divided by Phi(j/J). Midpoint conditioning and reflection."""
    # For -Z0 >= q/Q, keep each Brownian maximum below
    # q/Q - r*sqrt(1+u). Integrate the square of the two-sided normal mass.
    scaled = []
    for i in range(END+1):
        z = isqrt(i*i*(D-d)//(2*d))
        scaled.append((2*INTEGRAL[min(z,END)]//Q)**2)
    result = [0]
    for j in range(1,7*J//4+1):
        k = ceilroot((j*Q//J)**2*(D+d),D-d)
        prob = sum(DENSITY[q+1]*scaled[q-k] for q in range(k,END))
        result.append(prob//(Q*P*cdf(j)))
    return result


def far(length,d,j):
    """Upper probability in units 1/P of a distant winner of low noise.
    length is rounded down, d is the inner displacement, r = j/J."""
    # B(u)/u >= A*y*(1-y)/4 - r/(sqrt(1+u)+1).
    a = isqrt(length**3*S*S//16)
    h = isqrt((D+d)*S*S//(D-d))
    slope = a*d*(D-d)//(4*D**2) - up(j*S*S,J*(h+S))
    if slope <= 0:
        return P
    x = isqrt(slope*slope*2*d//(D-d))
    if x >= 6*S:
        return 1
    if x == 0:
        return P
    # 4 upper normal tails by reflection and Mills.
    return min(P,up(8*S*(PHI[x*M*HEIGHT//S]+2),5*x))


def credits(improve=None):
    center = {d:central(d) for d in range(1,D//2)}
    whole = [0]+[P*mass(-j*M//J)//cdf(j) for j in range(1,7*J//4+1)]
    # At each length allow a choice of noise truncation and reserve
    # for off-center losses. The first entry always works with zero reserve.
    rows = {}
    for length in range(7,97):
        hi = grid.root((length+1)**3,16)
        total = 0
        caps = {}
        for j in range(1,7*J//4+1):
            r = j*M//J
            w = r + up(134*(hi-r),1000)
            best = whole[j]
            if length < 96:
                best = max(best,P*mass(-r)//upper_mass(w))
            for d,probs in center.items():
                best = max(best,probs[j]-far(length,d,j))
            total += (2*j-1)*best
            if j in (J,7*J//4):
                caps[j] = UNIT*total//(J*J*P)
        if improve is not None:
            improve(length,caps)
        opts = [(caps[7*J//4],0,[])]
        for k,j in [(J,3*J//2),(J,2*J),(7*J//4,2*J),(7*J//4,3*J)]:
            if 96*j*j > length**3*J**2:
                continue
            reserve = UNIT*(j*j-k*k)//(J*J)
            prob = [P-far(length,d,j) for d in range(1,D//2)]
            assert prob == sorted(prob)
            if prob[-1]:
                opts.append((caps[k],reserve,prob))
        rows[length] = opts
    return rows


def advance(i,row,lower,opts):
    lo,hi = i//4,i//2
    values = list(map(add,row[lo:hi+1],lower[i-lo:i-hi-1:-1]))
    if len(opts)==1:
        return min(values)+opts[0][0]
    # Floors for nested displacement ranges. Values run from the most
    # unbalanced split toward the midpoint. Read each segment once.
    floors = []
    end = len(values)
    best = values[-1]
    for d in range(1,D//2+1):
        start = (D-d)*i//(2*D)-lo
        best = min(best,min(values[start:end]))
        floors.append(best)
        end = start
    assert end==0 and len(values)==hi-lo+1
    price = opts[0][0]
    for base,reserve,probs in opts[1:]:
        bonus = last = 0
        for level,prob in zip(floors[-2::-1],reversed(probs)):
            delta = min(reserve,level-best)
            bonus += (delta-last)*prob
            if delta==reserve or prob==0:
                break
            last = delta
        price = max(price,base+bonus//P)
    return best+price


def update(prev,layers,large,full=False,refine=None):
    out = prev if full else prev[:CUTOFF+1]+[0]*(SIZE-CUTOFF-1)
    method = grid.advance if refine is None else refine
    for i in range(4 if full else CUTOFF+1,B):
        out[i] = method(i,prev,layers[i])
    lower = [min(a,b) for a,b in zip([0]+prev,prev)]
    for i in range(B,SIZE):
        out[i] = advance(i,prev,lower,large[i//N])
        if refine is not None and i<len(layers):
            out[i] = max(out[i],refine(i,prev,layers[i]))
        if full:
            lower[i] = min(out[i-1],out[i])
    return out


def guarded_root(row,lower,variance):
    """At length 33 only. variance/100 lower bounds the common Gaussian
    variance. Lose at most 0.0034 of the payment cap for the unguarded wall."""
    assert variance in (45,50)
    price = UNIT*variance*(9946-9*34)//10**6
    j = 9*J//4
    reserve = UNIT*(100*j*j-9*variance*J*J)//(100*J*J)
    prob = [P-far(33,d,j) for d in range(1,D//2)]
    assert prob == sorted(prob)
    opts = [(price,0,[]),(price,reserve,prob)]
    return grid.normalized(33*N,advance(33*N,row,lower,opts))


def run(layers,improve=None,offset_milli=181,refine=None):
    large = credits(improve)
    for l in (7,12,20,33,48,64,96):
        print("length",l,"noise millionths",large[l][0][0]*10**6//UNIT,flush=True)
    full = update([0]*SIZE,layers,large,True,refine)
    for start in (7*N//4,3*N,5*N,6*N,8*N,12*N,16*N,24*N):
        print("full from cell",start,stats(full,start,SIZE),flush=True)
    assert stats(full,24*N,SIZE)[0] >= 773000
    offset = up(offset_milli*UNIT,1000)
    assert large[96][0][0] >= offset
    shifted = stats([v+offset_milli*UNIT//1000 for v in full],24*N,SIZE)
    print("full with offset",shifted,flush=True)
    assert shifted[0] >= 791900
    row = [4*i**3*U//3 if i<CUTOFF else 0 for i in range(SIZE)]
    for depth in range(1,9):
        if depth==8:
            i = 33*N
            lower = [min(a,b) for a,b in zip([0]+row,row)]
            for v,minimum in ((45,674900),(50,680200)):
                result = guarded_root(row,lower,v)
                print("guarded at 33",v,result,flush=True)
                assert result >= minimum
            print("child floors at 33",
                  [grid.normalized(i,min(map(add,row[j:i//2+1],lower[i-j:i-i//2-1:-1])))
                   for j in [i//4]+[i//2-k*N for k in (7,6,5,4,3,2,1)]],flush=True)
        row = update(row,layers,large,refine=refine)
        print("depth",depth,stats(row,32*N,SIZE),"at 33",grid.normalized(33*N,row[33*N]),flush=True)
    assert stats(row,32*N,SIZE)[0] >= 474700
    assert grid.normalized(33*N,row[33*N]) >= 634900
    return (stats(full,24*N,SIZE)[0],shifted[0],stats(row,32*N,SIZE)[0],
            grid.normalized(33*N,row[33*N]))


if __name__ == "__main__":
    data = [[] for _ in range(B)]
    for cell in range(4,B):
        data[cell] = extrema(cell,K,N)[1]
    run(data)
