"""Uniform lower sums for signed CART histories. See notes/cart-signed.md."""
from argparse import ArgumentParser
from math import isqrt
from operator import add
from strip import M, P, mass, strip, up

N = 192       # length cells per unit
K = 96        # layers in the noise magnitude
B = 6*N       # use one uniform credit above this length
U = 12*K*K    # one cost unit is 1/(16*N^3*U)


def root(n, d):
    """Upper sqrt(n/d), in height units."""
    return isqrt(n*M*M//d)+1


def layer(i, j):
    # i/N <= l < (i+1)/N, A² between h/den and H/den.
    h, H, den = i**3, (i+1)**3, 16*N**3
    A = root(H,den)
    r = root(h*j*j,den*K*K)
    w = r + up(117*A,1000)
    v = r + 2*A
    # Small positive charge needs the strip [-v,w] and max >= -r.
    # On the negative switch, max < -r can also pay too little if
    # the minimum is at least -v2. Both tests inside the upper clip
    # define one increasing event (after removing the cap max <= w).
    bad = strip(-v,w)[1]-strip(-v,-r)[0]
    if 12*h*j*j >= (9*h-7*H)*K*K:
        v2 = up(134*A,1000) + root((16*H-9*h)*K*K+12*h*j*j,12*den*K*K)
        bad = min(strip(-v,w)[1],bad+strip(-v2,-r)[1])
    assert bad >= 0 and mass(w)>0
    return max(0,P-up(P*bad,mass(w)))


def payments(i):
    return [layer(i,j) for j in range(1,K+1)]


def credit(i, target, layers):
    """Integral to the chosen cap, with a possibly fractional last layer."""
    assert 3*i**3*U//4 <= target <= i**3*U
    prev = total = 0
    for j,prob in enumerate(layers,1):
        x = min(target,12*i**3*j*j)
        total += (x-prev)*prob
        if x == target:
            return total//P
        prev = x
    raise AssertionError("missing layer")


def advance(i, prev, layers, trace=None):
    # j is the cell of the shorter child. The longer is i-j or i-j-1.
    b0 = b1 = i**3*U*10
    for j in range(i//4,i//2+1):
        k = i-j
        kids = prev[j] + min(prev[k],prev[k-1])
        gain = max(3*i**3*U//4,4*i*j*(i-j)*U)
        b0 = min(b0,kids)
        b1 = min(b1,kids+gain)
    value = credit(i,b1-b0,layers)
    if trace:
        print(i,b1-b0,value,file=trace)
    return b0 + value


def normalized(i, cost):
    # 3.63 times cost divided by upper end of cell, in millionths.
    return 3630000 * cost // (16*N*N*U*(i+1))


def large_credit():
    # F(-r) bounds the chance that max Y <= -r. For length >=6,
    # the negative switch pays at least A²/6 > 1 beyond the child biases.
    total = sum((2*j-1)*mass(-up(M*j,K)) for j in range(1,K+1))
    return 16*N**3*U*total//(K*K*P)


def finite(layers, trace):
    # For the cutoff cell use zero regardless of the actual side of 0.67.
    size = 96*N+1
    cutoff = 67*N//100
    base = [4*i**3*U//3 if i<cutoff else 0 for i in range(size)]
    prev = base.copy()
    bonus = large_credit()
    if trace:
        print(N,B,16*N**3*U,bonus,file=trace)
    for depth in range(1,9):
        out = base.copy()
        for i in range(cutoff+1,B):
            out[i] = advance(i,prev,layers[i],trace)
        # Only uncharged (or uniformly charged) large nodes use this minimum.
        lower = [min(a,b) for a,b in zip([0]+prev,prev)]
        for i in range(B,size):
            a, b = i//4, i//2
            out[i] = bonus + min(map(add,prev[a:b+1],lower[i-a:i-b-1:-1]))
        prev = out
        result = min((normalized(i,out[i]),i) for i in range(32*N,size))
        print("depth",depth,result,"at 33",normalized(33*N,out[33*N]),flush=True)
    assert result[0] >= 295300 and normalized(33*N,out[33*N]) >= 463400


def main():
    args = ArgumentParser()
    args.add_argument("--trace", help="write thresholds and credits for mesh diagnostics")
    path = args.parse_args().trace
    layers = [[]]+[payments(i) for i in range(1,B)]
    # No forced stopping, including below 0.67. Ignore all cells below 4/N.
    full = [0]*B
    for i in range(4,B):
        full[i] = advance(i,full,layers[i])
    result = min((normalized(i,full[i]),i) for i in range(B//4,B))
    print("direct",result,flush=True)
    assert result[0] >= 602800
    print("large credit",large_credit(), "units of",16*N**3*U,flush=True)
    if path:
        with open(path,"w",encoding="ascii") as trace:
            finite(layers,trace)
    else:
        finite(layers,None)


if __name__ == '__main__':
    main()
