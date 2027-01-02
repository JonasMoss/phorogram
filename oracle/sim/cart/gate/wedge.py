"""Upper sums for the two local tests using both raw bridge extrema."""
from argparse import ArgumentParser
from math import isqrt
from operator import add
from strip import M, P, mass, strip, up
import signed as grid


def upper_mass(w):
    """Upper F(w), with reflection for the missing lower tail."""
    return min(P,strip(-6*M,w)[1]+1)


def extrema(i, count, n):
    """Failure bounds in one length cell, first as stated, then with
    the guaranteed partial payment on a negative switch."""
    den = 16*n**3
    alo = isqrt(i**3*M*M//den)
    ahi = grid.root((i+1)**3,den)
    # -min Y <= 1.289 A, max Y <= -A/2 on a small negative win.
    small = up(1289*ahi,1000)
    cap = -(alo//2)
    denom = mass(cap)
    rare = min(P,up(P*strip(-small,cap)[1],denom)) if denom else P
    # Accumulate a staircase over -r_j < max Y <= w_j, extending
    # by at most one band on each side at each step.
    lo = hi = 0
    positive = both = 0

    def step(x,y):
        if y<=x:
            return 0,0
        h = max(ahi+y,up(867*ahi,1000)+up(1000*y,866) if y>0 else ahi+y)
        v = ahi+h
        def diff(z):
            return strip(-z,y)[1] - strip(-z,x)[0]
        return diff(v),diff(max(v,small))

    b0,b1 = [],[]
    for j in range(1,count+1):
        r = up(ahi*j,count)
        # h*(r + A*(1-h)) <= r + (1-h)*(ahi-r)
        w = r + up(134*(ahi-r),1000)
        a,b = step(-r,lo)
        c,d = step(hi,w)
        lo,hi = -r,w
        positive += a+c
        both += b+d
        assert 0 <= positive and 0 <= both
        f = mass(w)
        # For wide strips avoid summing many small quadrature errors.
        # A single rectangle and a half-line difference are alternatives.
        v = 2*ahi+r
        flat = strip(-v,w)[1] - strip(-v,lo)[0]
        pos = min(up(P*min(positive,flat),f), P-P*mass(lo)//upper_mass(w))
        union = up(P*min(both,flat)+P*strip(-small,lo)[1],f)
        miss = min(P,union,pos+rare)
        b0.append(P-miss)
        # The compensated cap is at least 3/4 times the cell lower A².
        switch = 12*i**3*j*j >= (9*i**3-7*(i+1)**3)*count**2
        b1.append(P-(miss if switch else min(pos,P)))
    return b0,b1


N, K, U = grid.N, grid.K, grid.U
B = 7*N
SIZE = 96*N+1
CUTOFF = 67*N//100
UNIT = 16*N**3*U


def large_credit(length):
    """Partial switch credit above length 7, using a whole-unit upper edge."""
    assert length>=7
    upper = grid.root((length+1)**3,16)
    total = 0
    for j in range(1,K+1):
        r = up(M*7*j,4*K)
        w = r + up(134*(upper-r),1000)
        # The negative switch always pays A²/6 >= (7/4)².
        prob = P*mass(-r)//upper_mass(w)
        total += (2*j-1)*prob
    return UNIT*49*total//(16*K*K*P)


def stats(row,lo,hi):
    return min((grid.normalized(i,row[i]),i) for i in range(lo,hi))


def update(prev, layers, large):
    out = prev[:CUTOFF+1]+[0]*(SIZE-CUTOFF-1)
    for i in range(CUTOFF+1,B):
        out[i] = grid.advance(i,prev,layers[i])
    lower = [min(a,b) for a,b in zip([0]+prev,prev)]
    for i in range(B,SIZE):
        a,b = i//4,i//2
        out[i] = large[i//N]+min(map(add,prev[a:b+1],lower[i-a:i-b-1:-1]))
    return out


def main():
    args = ArgumentParser()
    args.add_argument("--children", help="write depth-seven child bounds, in integer cost units")
    path = args.parse_args().children
    rows = [[[] for _ in range(B)] for _ in range(2)]
    for i in range(4,B):
        rows[0][i],rows[1][i] = extrema(i,K,N)
    for mode,layers in enumerate(rows):
        print("partial" if mode else "two tests",flush=True)
        full = [0]*B
        for i in range(4,B):
            full[i] = grid.advance(i,full,layers[i])
        direct = stats(full,B//4,B)
        earlier = stats(full,3*N//2,B)
        print("direct",direct,"from 1.5",earlier,flush=True)
        assert direct[0] >= (750800 if mode else 692100)
        assert earlier[0] >= 644100
        large = [large_credit(j) if mode and j>=7 else 0 for j in range(97)]
        row = [4*i**3*U//3 if i<CUTOFF else 0 for i in range(SIZE)]
        for depth in range(1,9):
            row = update(row,layers,large)
            if path and depth == 7:
                with open(path,"a" if mode else "w",encoding="ascii") as out:
                    print(*row,file=out)
            print("depth",depth,stats(row,32*N,SIZE),"at 33",grid.normalized(33*N,row[33*N]),flush=True)
        subtotal = grid.normalized(33*N,row[33*N]-large[33])
        print("child subtotal at 33",subtotal,flush=True)
        print("child subtotal 32 to 96",
              min(grid.normalized(i,row[i]-large[i//N]) for i in range(32*N,SIZE)),flush=True)
        assert stats(row,32*N,SIZE)[0] >= (386100 if mode else 310200)
        assert subtotal >= (593900 if mode else 525600)


if __name__ == "__main__":
    main()
