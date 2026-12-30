"""Full-pruning CART with the two-extrema payment and optional midpoint tangents."""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction
from functools import partial
from pathlib import Path
from math import isqrt
from subprocess import run

import ranges as r
import shape
from barrier import tangent, credits_by_pin, cap_test, PIN, RAD
from propagate import D, FREE, HEIGHTS, M, integrate, steps
from collar_pair import checks

SLOPES = [HEIGHTS.index(h*D//r.D) for h in r.WALLS]+[FREE]
assert all(h*D%r.D==0 for h in r.WALLS)


def peak_price(i,prev):
    """Return the complete two-extrema estimate for any pair of slope indices."""
    a = 1+isqrt(((i+1)**3*M*M-1)//(16*r.N**3))
    g = 3*i**3*r.U//4
    b = 4*i**3*r.U//3
    base,diff,_ = shape.floors(i,prev)
    assert base<=g and base+diff<=b
    full = [b if cap<=0 else base+diff for _,cap,_ in steps(a)]
    return partial(integrate,a,base,full,g,r.UNIT)


def tighten(i,prev,options):
    if i>=17*r.N//4:
        return options
    price = peak_price(i,prev)
    best = 0
    for j in reversed(range(len(SLOPES))):
        alt = price(SLOPES[j],FREE)
        options[j] = best = max(best,options[j],alt)
    return options


SCALE = 10**6
LINES = (-32,0,32,64)
W = len(LINES)
MAP = [bisect_left(LINES,h) for h in r.WALLS]+[W]
assert r.D==64 and r.N==192


def heights(path,n,m):
    """Load price and six cumulative masses for each line and orientation."""
    data={}
    with open(path) as file:
        for line in file:
            k,*a=map(int,line.split())
            assert k not in data and n<=k<8*n and len(a)==7*(2*W+1)*m
            buckets=[]
            for j in range(m):
                start=j*7*(2*W+1)
                row=[]
                for h in range(2*W+1):
                    s=start+7*h
                    price,*cdf=a[s:s+7]
                    assert 0<=price<=SCALE and 0<=cdf[0]<=cdf[-1]<=SCALE and sorted(cdf)==cdf
                    row.append((price*r.UNIT, *cdf))
                buckets.append(row)
            data[k]=buckets
    assert set(data) == set(range(n,8*n)) and r.N%n==0 and m>0
    return partial(pointwise,data,n,m)


def pointwise(data,n,m,i,prev,states,options):
    buckets=data.get(i*n//r.N)
    if buckets is None:
        return options
    best=[10**6*r.UNIT]*(W+1)
    for j in range(i//4,i//2+1):
        first=max(0,4*m*j//(i+1)-m)
        last=min(m-1,4*m*(j+1)//i-m)
        assert first<=last
        kids=r.children(i,j,prev,states,True,q=2)
        assert kids==sorted(kids,reverse=True)
        # Upper edges -1.5,-1,...,1. Drop all bonuses above 1.
        diff=[a-b for a,b in zip(kids[1:7],kids[2:7]+[kids[-1]])]
        gain=max(3*i**3*r.U//4,4*i*j*(i-j)*r.U)
        tail=min(gain,r.UNIT)+kids[-1]
        for b in range(first,last+1):
            money=[min(tail,kids[-1]+(t[0]+sum(x*y for x,y in zip(diff,t[1:])))//SCALE)
                   for t in buckets[b]]
            free=money[-1]
            best[-1]=min(best[-1],free)
            left=right=free
            for h in reversed(range(W)):
                left=max(left,money[h])
                right=max(right,money[h+W])
                best[h]=min(best[h],left,right)
    return [max(x,best[h]) for x,h in zip(options,MAP)]


def fresh_blocks(prices):
    """Full-mass prices in millionths. Keep the root noise separate."""
    n=r.N
    assert n==192 and SCALE==10**6 and 36342**3 < 48*10000**3
    for i in range(288,1106):
        direct,selected=prices[i]
        assert 0<=direct<=selected<=((i+1)**3*SCALE)//(12*n**3)+1
    assert 697**3 < 48*n**3 < 698**3
    print("fresh matched residual",prices[697],flush=True)
    assert prices[697][0]>=2319529 and prices[697][1]>=2322337

    def normalized(a,b):
        return min(((prices[i][1]+SCALE)*36342*n//(10000*(i+1)),i)
                   for i in range(a,b+1))
    for a,b,bound in [(446,1105,3001748),(451,1094,3011314),
                      (460,1087,3021943),(480,1055,3048703),
                      (495,990,3073570)]:
        answer=normalized(a,b)
        print("fresh normalized",a,b,answer,flush=True)
        assert answer[0]>=bound

    def gap(i):
        # k fixed equal bins cost k+length^3/(12 k^2) on this interval.
        def margin(k):
            return (prices[i][1]-(k-1)*SCALE
                    + (-(i+1)**3*SCALE)//(12*n**3*k*k))
        return max(margin(2),margin(3)),i
    for a,b,bound in [(576,1055,79200),(556,1091,23272),(549,1102,4340)]:
        result=min(gap(i) for i in range(a,b+1))
        print("fresh excess over two or three equal bins",a,b,result,flush=True)
        assert result[0]>=bound


def line_caps(caps):
    """Lower truncated payments at 1 and 49/16 in millionths."""
    high=caps[0][0]
    assert caps[0][1]==0 and r.UNIT%16==0
    # min(Q,1) >= 16/49 min(Q,49/16). Recover the direct price
    # for truncation at one when stored in the displacement table.
    low=16*high//49
    for base,reserve,_ in caps[1:]:
        if 4*reserve in (5*r.UNIT,12*r.UNIT):
            low=max(low,base)
    return [low*SCALE//r.UNIT,high*SCALE//r.UNIT]


def balanced_limit(data):
    """Adversarial halves at cell 2300 for the upper recurrence in §8."""
    assert len(data)==595 and r.N==192 and SCALE==10**6
    # For a physical slope above -1/16 the converted label exceeds
    # one. Thus both indices are among 18 (1.5), 19 (2), 20 (free).
    assert 2300*10>119*192 and 119**3>39**2*1000 and 12*4<7**2
    v=data[18*19//2+18]
    assert v==6740023
    assert all(data[h*(h+1)//2+k]<=v for h in range(18,21) for k in range(18,h+1))
    L=3634242
    assert L**3>48*SCALE**3
    assert L*(v+3062500)*192<2972599*2301*SCALE
    assert L*(v+3152858)*192<3*2301*SCALE**2
    assert L*(6830381+3062500)*192<3*2301*SCALE**2
    # At the last split use z = 1/sqrt(2), hence a 1/4 shift.
    assert 2300**3>41**2*192**3 and 41*8-64-7>256 and 41+8>48
    shifted=max(data[h*(h+1)//2+k] for h in (19,20) for k in range(18,h+1))
    assert shifted==6676623
    assert L*(shifted+3062500)*192<2953374*2301*SCALE


def offsets(cost):
    """Push the 0.494384 offset back one more factor of two in length."""
    # A negative switch pays all layers through radius 7/2
    # starting at length 384.
    assert PIN==128 and RAD==64 and 384**3 >= 96*49//4
    assert 0 < 90 < 3*PIN//4
    assert cap_test(None,credits_by_pin(384,7*RAD//2),90)
    assert 90**2*SCALE//PIN**2 == 494384
    n=12
    assert SCALE==10**6 and len(cost)==288*n
    # Unrestricted prices suffice. At all these splits the average
    # local payment is at least 0.494384 under the incoming restrictions.
    for i in range(384*n,768*n):
        cost[i]=494384+min(cost[j]+min(cost[i-j],cost[i-j-1])
                           for j in range(i//4,i//2+1))
    minima=[]
    for first,last,extra in [(96,192,SCALE),(192,384,494384),(384,768,494384)]:
        row=min(((cost[i]+extra)*363*n//(100*(i+1)),i)
                for i in range(first*n,last*n))
        print("unrestricted",first,last,"minimum and cell",row,flush=True)
        minima.append(row[0])
    # Exact minimum before rounding the quotient. A split into
    # two copies of cell 2333 is allowed throughout cell 4667
    # by taking halves. Its upper endpoint doubles exactly.
    assert cost[2333]==110301040
    assert cost[4667]==2*cost[2333]+494384
    assert (cost[2333]+494384)*n*194500000==110795424*2334*SCALE
    assert all((cost[i]+494384)*2334 >= (cost[2333]+494384)*(i+1)
               for i in range(192*n,768*n))
    return minima


def frontier_caps(prices):
    """Price ceilings for arbitrary upper trees, cart-propagation.md §8."""
    assert SCALE==10**6 and 3634242**3 > 48*SCALE**3
    assert [(i,n) for i,n,_ in prices] == [
        (i,n) for n,a,b in [(48,12,96),(12,96,384)] for i in range(n*a,n*b)]
    # M(l) + 2 <= 0.719396 l throughout [26,384).
    assert all((price+2*SCALE)*n<=719396*i for i,n,price in prices if i>=26*n)
    assert 3634242*(719396*26+2740000)<2997453*26*SCALE
    # Stop at the first length below T. Check the maximum over all
    # labels with the reciprocal-length charge of (B), then add the
    # constant part using N/R <= 9/(4T). All prices are in millionths.
    for T,h,g,limit in [(48,495200,6618821,3451642),
                        (76,520000,7230332,2998947),
                        (96,533000,6591927,2760743),
                        (384,564000,6110360,2245381)]:
        assert all(4*i*n*price+3800000*T*n*n<=4*i*(h*i+g*n)
                   for i,n,price in prices if T*n<=4*i and i<T*n)
        assert 3634242*((4*T*h+9*g)*380+16*658*SCALE)<limit*4*T*380*SCALE
        print("frontier",T,"upper bound",limit,flush=True)
    # For signed CART on R=35*2^k use E N <= 1.06 R/35. Take
    # 2b^2=72 in the reflection bound, independently of the cutoff.
    # M(l) + 72/l <= 0.445 l + 9.303 on every cell of [12,48).
    assert all(i*n*price + 72*SCALE*n*n <= i*(445000*i + 9303000*n)
               for i,n,price in prices if i < 48*n)
    assert 3634242*(445000*72*35+6580000*35+9303000*72*106//100) < 2973308*72*35*SCALE
    print("signed frontier 48 at 35 * 2^k upper bound",2973308,flush=True)


def window_frontier(rows):
    """Lower prices on first crossing 360 with a shared Gaussian on the window."""
    actual=[(n,i,cost) for n,i,cost,*_ in (map(int,row.split()) for row in rows)]
    assert [(n,i) for n,i,_ in actual]==[
        (n,i) for n,a,b in ((48,12,96),(12,96,384)) for i in range(a*n,b*n)]
    assert 3634241**3 < 48*SCALE**3
    direct,cell = min((3634241*n*(c+SCALE)//(SCALE*(i+1)),i)
                      for n,i,c in actual if i<360*n)
    assert direct>=2079653
    print("common unit below 360",direct,cell,flush=True)
    assert all(3634241*n*(c+SCALE)>=2099774*SCALE*(i+1)
               for n,i,c in actual if i<84*n)
    # For a leaf with l < 170 the parent displacement exceeds 9.5.
    for a,b,extra in ((90,170,SCALE),(170,360,0)):
        bound,cell=min((3634241*n*(i*(c+998000+extra)-25*n*SCALE)//(SCALE*i*(i+1)),i)
                       for n,i,c in actual if a*n<=i<b*n)
        assert bound>=2077220
        print("window frontier",a,b,bound,cell,flush=True)


def record_frontier(rows,pairs):
    """Joint short and long length penalties, cart-propagation §8."""
    fine=[(192,i,max(pairs[i]),max(pairs[i])+1520000) for i in range(1920,2304)]
    for row in rows:
        n,i,_,high,_,_,paired,_=map(int,row.split())
        if i<48*n:
            assert 0<=high-1520000<=paired<=high+1520000
            fine.append((n,i,high,paired))
    assert len(fine)==384+1728
    # Last four columns are e_7/2, e_11/2, e_7 and the normalized cap.
    # test_cut_pressure.py verifies the three inputs on the displacement.
    # B is in physical units. All other quantities are millionths.
    for T,B,c,C,h,g,a,b,d,w,e1,e2,e3,limit in (
        (40,64,9500,70550000,490500,6004000,164000,0,1700000,20710000,
         606000,16300,250,2996000),
        (44,77,0,77000000,490700,7605000,42000,146000,110000,15760000,
         555000,13700,190,2985000),
        (48,85,0,85000000,499800,7467000,0,294000,0,14450000,
         515000,11700,150,2869000),
        (48,85,7200,93450000,497200,6364000,23000,185000,40000,15000000,
         515000,11700,150,2752000)):
        s=T-12
        if c:
            assert 16*c*(C-B*(SCALE+c)) >= 950000**2
        else:
            assert C==B*SCALE
        assert w*T>=g+w
        for n,i,high,paired in fine:
            if 4*i<T*n or i>=T*n:
                continue
            # Bound n*i*(price+C/l-h*l) at the lower endpoint.
            y=n*i*(paired if c else high)+C*n*n-h*i*i
            # Use the upper endpoint on each decreasing hinge.
            rebate=sum(rate*max(0,(s-D)*n-i-1) for D,rate in ((7,a),(11,b),(14,d)))
            assert y <= i*(n*g+rebate)
            assert 9*y <= 4*n*i*(g+w)
        value=(Fraction(658*(SCALE+c),100*B)+h
               +Fraction(g*SCALE+a*e1+(b+w)*e2+d*e3,s*SCALE))
        # Leave 10^-7 for the signed deletion estimate (60).
        assert 3634242*value/SCALE+Fraction(1,10)<limit
        print("record frontier",T,"paired" if c else "all",limit,flush=True)


def shared_lower(rows):
    """Terminal credits after first crossing 84, in millionths."""
    actual=[(n,i,base) for n,i,_,_,_,_,_,base in (map(int,row.split()) for row in rows)
            if 21*n<=i<84*n]
    assert [(n,i) for n,i,_ in actual]==[(48,i) for i in range(21*48,84*48)]
    for start,end,extra in ((21,35,200000),(35,84,0)):
        # The reciprocal cost uses the lower cell length, the final
        # normalization the upper one. Extra is paid for by a record tail.
        bound,cell=min((3634241*n*(3*i*(base+987000+extra)-47*n*SCALE)
                        //(3*SCALE*i*(i+1)),i)
                       for n,i,base in actual if start*n<=i<end*n)
        assert bound>=2101900
        print("shared lower",start,end,bound,cell,flush=True)
    assert 2101900*84*SCALE-20000*3634242>2101000*84*SCALE


def extend_slopes(program,pairs,large):
    """Use physical endpoint slopes in both orientations through length 384."""
    assert r.N==192 and r.UNIT==r.mid.UNIT
    data=[line_caps(large[length]) for length in range(12,96)]
    data.extend(pairs[i] for i in range(3*r.N,12*r.N))
    raw="".join(" ".join(map(str,line))+"\n" for line in data)
    process=run([program,"--records"],input=raw,text=True,stdout=-1,check=True)
    window_frontier(process.stdout.splitlines())
    record_frontier(process.stdout.splitlines(),pairs)
    shared_lower(process.stdout.splitlines())
    rows=iter(process.stdout.splitlines())
    results=[]
    coarse={}
    prices=[]
    for n,first,last,offset in ((48,12,96,SCALE),(12,96,384,494384)):
        best=None
        for j in range(first*n,last*n):
            cells,index,cost,high,flat,one,_,_=map(int,next(rows).split())
            assert cells==n and index==j and 0<=cost<=high<500*SCALE
            assert 0<=flat<=high and 0<=one<=high
            prices.append((index,cells,high))
            if n==12:
                coarse[j]=cost
            val=(cost+offset)*363*n//(100*(j+1)),j
            if best is None or val<best:
                best=val
        results.append(best[0])
        print("slope cells per unit",n,"minimum and cell",best,flush=True)
    assert next(rows,None) is None
    frontier_caps(prices)
    assert results[1]>=2064259
    return results[0],offsets(coarse)


def check_prices(data,index,seed):
    """Check the slope and support order on both sides of the triangle."""
    assert len(data)==595
    def value(x,y):
        h,k=max(x,y),min(x,y)
        return data[h*(h+1)//2+k]
    # At either reach a larger finite slope is a weaker restriction.
    # The longer reach also implies the quarter at the same slope.
    for k in range(34):
        for h in range(20):
            assert value(h,k)>=value(h+1,k)
        for h in range(21,34):
            assert value(h,k)>=value(h-21,k)
            if h<33:
                assert value(h,k)>=value(h+1,k)
    assert value(20,20)>=seed
    assert value(21,21)<=((index+1)**3*SCALE)//(12*r.N**3)+1
    return value(20,20)


def locations(program,full,large,*,pressure=False):
    """Seed both-line states with the weaker unrestricted estimate."""
    assert r.N==192
    base=[v*SCALE//r.UNIT for v in full[:12*r.N]]
    raw="".join(f"{v}\n" for v in base)
    if pressure:
        result=run([program,"--pressure"],input=raw,text=True,stdout=-1,check=True)
        from witness_price import pressure_data,pressure_bands,height_bracket
        saved=Path(__file__).with_name("pressure.txt").read_text().splitlines()
        rows=[line.rsplit(" ",1) for line in result.stdout.splitlines()]
        assert [a for a,b in rows]==saved
        revised=[]
        for a,b in rows:
            words=a.split()
            # Box 36 has no other short-arm credit before the adjustment.
            assert int(b)>=int(words[5]) and (b==words[5] or words[6]=="0")
            words[5]=b
            revised.append(" ".join(words))
        tests=pressure_data(revised)
        for w in (3003097,3003098):
            knots=height_bracket(pressure_bands(36,tests[36],w),whole=True)
            if w==3003097:
                assert all(lo>=0 for lo,hi in knots)
            else:
                assert any(hi<0 for lo,hi in knots)
        print("pressure rows match",flush=True)
        return
    process=run([program],input=raw,text=True,stdout=-1,check=True)
    rows=process.stdout.splitlines()
    assert len(rows)==12*r.N-288
    updated=full[:]
    fresh={}
    pairs={}
    for j,line in enumerate(rows,288):
        index,*data,direct,selected=map(int,line.split())
        fresh[j]=(direct,selected)
        assert index==j
        pairs[j]=data
        price=check_prices(data,j,base[j])
        if j==1368:
            assert price>=3327023
        updated[j]=max(updated[j],price*r.UNIT//SCALE)
    balanced_limit(pairs[2300])
    fresh_blocks(fresh)
    near=r.mid.stats([v+r.UNIT for v in updated],1,12*r.N)
    print("below length 12 from cell 1",near,flush=True)
    middle,tail=extend_slopes(program,pairs,large)
    assert near[0]>=2175731 and middle>=2086218
    assert all(v>=b for v,b in zip(tail,(2077804,2067801,2067801),strict=True))
    assert 3634241**3 < 48*SCALE**3
    assert 3634241*110795424 > 2070217*194500000
    assert 363*110795424*19450000000==100*194500000*40218738912
    assert min(middle,near[0],tail[0])*19450000000>40218738912*SCALE


def main(paired=None, *, tangents=False,pin=None,program=None,pressure=False):
    if not __debug__:
        raise RuntimeError('enable assertions')
    checks()
    data = [[] for _ in range(r.END)]
    for i in range(4,r.END):
        data[i] = r.extend(i,r.bands(i,r.K) if i<r.B else r.overlap(i))
    large = r.mid.credits(tangent if tangents else r.improve)
    if tangents:
        for length in (7,12,16,24,33,48,64,96):
            print("length",length,"local credit in millionths",
                  large[length][0][0]*10**6//r.UNIT,flush=True)
    method = partial(r.price,both=True,q=16)
    estimate = tighten if paired is None else paired(data)
    minimum,offset = (973821,325) if tangents else (973800,259)
    if pin is not None:
        minimum = 1057200
    after = partial(locations,program,pressure=pressure) if program else None
    result = r.full_bound(data,large,method,minimum,tighten=estimate,
                          offset=offset,pin=pin,after=after)
    if pin is not None:
        assert tangents and result >= 1162776
        assert 36342*result > 36300*1164120
    if tangents:
        assert result >= 1092922
        assert 36342**3 < 48*10000**3
        assert 36342*result > 36300*1094180
    else:
        assert result >= 1059000


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tangents",action="store_true",
                        help="include the conditional midpoint test for lengths from seven")
    parser.add_argument("--height",metavar="TABLE",
                        help="add the fixed-location test from height.cpp (16 32 64 6 16 128)")
    parser.add_argument("--locations",metavar="PROGRAM",
                        help="average over winning locations with the location.cpp executable")
    parser.add_argument("--pressure",action="store_true",
                        help="reproduce the two height tests at cell 1368 instead of the extension")
    args = parser.parse_args()
    if args.pressure and not args.locations:
        parser.error("--pressure requires --locations")
    if args.locations and not args.height:
        parser.error("--locations requires --height")
    main(tangents=args.tangents or bool(args.height),
         pin=heights(args.height,16,32) if args.height else None,program=args.locations,
         pressure=args.pressure)
