"""Independent diagnostics for the parent-noise partition. No proof inputs."""
from argparse import ArgumentParser
from math import sqrt
from ranges import (D, WALLS, N, K, U, UNIT, LOW, HIGH, END, GROUPS,
                    Q, indices, children, floors, radii)


def check_indices(args,pmin,pmax,lo,hi,q):
    """Check every selected wall against the real-valued cell envelope."""
    ids = indices(*args,q)
    assert ids == sorted(ids) and ids[-1] == len(WALLS) and len(ids)==5*q+2
    coeff = (1/pmin-1.75)/2
    signal = ((hi if coeff>=0 else lo)/N)**1.5/4
    factor = 1/(4*sqrt(1-pmax))
    for t,h in enumerate(ids[:-1],-2*q):
        if h < len(WALLS):
            target = coeff*signal + (t/q)*(factor if t>0 else .25)
            assert WALLS[h]/D >= target-1e-13,(args,t,h,target)


def slopes(q):
    long = short = 0
    for i in range(4*LOW//3,END):
        for j in range(i//4,i//2+1):
            k = i-j
            if LOW<=k<=HIGH:
                check_indices((2*i,max(2*k-2,i),k-1,k+1,i+1,j),
                              max(.5,1-(j+1)/i),1-j/(i+1),k-1,k+1,q)
                long += 1
            if LOW<=j<HIGH and 3*j>i:
                check_indices((i+1,j,j,j+1,2,1),j/(i+1),.5,j,j+1,q)
                short += 1
    print('wall rows checked for longer and shorter children',long,short,flush=True)


def direct(i,base,cap,regions,q):
    """Check every bin separately by squaring the claimed bounds.
    Include the exact fractional last layer. No frontier or root rounding."""
    neg,pos = radii(i,base,cap,regions,q)
    assert pos == sorted(pos)
    scale = i**3*U
    s = 2*GROUPS**2
    tests = 0
    for d,row in enumerate(regions):
        assert row == sorted(row,reverse=True)
        for m,cost in enumerate(row):
            t = 2*q-m if m<=2*q else m-2*q-1
            lo = t*t*UNIT//q**2
            hi = scale if m in (0,5*q+1) else (t+1)**2*UNIT//q**2
            assert cost+lo>=base
            for j,(v,w) in enumerate(zip(neg,pos),1):
                # All squared radii are measured in units of 1/(UNIT*K²).
                remaining = min(j*j*scale,cap*K*K)+(base-cost)*K*K
                if remaining<=lo*K*K:
                    continue
                r2 = min(hi*K*K,remaining)
                if m<=2*q:
                    assert (s-d*d)**2*r2 <= (v*s)**2*scale,(i,d,t,j,v)
                else:
                    assert s*s*r2 <= (w*s+K*d*d)**2*scale,(i,d,t,j,w)
                tests += 1
    return tests


def layers(q):
    # Monotone synthetic wall values, with variation across length cells
    # to exercise changes of the minimizing pair and of the active bin.
    assert UNIT%q**2==0
    prev = [(i*UNIT//(5*N))*(100+i%7)//100 for i in range(END)]
    states = [[x+(len(WALLS)-h)*(1+i%9)*x//120 if LOW<=i<HIGH else x
               for h in range(len(WALLS)+1)] for i,x in enumerate(prev)]
    count = 0
    for both in (False,True):
        for i in (640,753,959,960,961,1109,1343,1344,1441,1792,2017,2303):
            b,c,regions = floors(i,prev,states,both,q)
            # Recompute the guaranteed floor over pairs before grouping.
            base = top = 10*i**3*U
            for j in range(i//4,i//2+1):
                row = children(i,j,prev,states,both,q)
                assert row[-1]==prev[j]+min(prev[i-j-1],prev[i-j])
                top = min(top,row[-1]+max(3*i**3*U//4,4*i*j*(i-j)*U))
                for m,x in enumerate(row):
                    t = 2*q-m if m<=2*q else m-2*q-1
                    base = min(base,x+t*t*UNIT//q**2)
            assert b==min(base,top) and b+c==top
            if c:
                count += direct(i,b,c,regions,q)
    print('feasible layer and range combinations checked',count,flush=True)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--steps',type=int,choices=(4,8,16),default=Q)
    args = parser.parse_args()
    layers(args.steps)
    slopes(args.steps)
