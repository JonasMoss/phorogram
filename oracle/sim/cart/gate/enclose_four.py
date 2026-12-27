"""Integer enclosures for the three-wall example on four cells. See enclose_four.md."""
import csv
import sys
from fractions import Fraction as F
from math import isqrt
from typing import NamedTuple

Q = 65536         # noise and contrast units per one
P = 10**12        # density and probability units per one
STEP = Q // 1024  # maximum width of an integration cell
TAIL = -7*Q
E = 200           # absolute cdf error in units of 1/P


def up(x, y):
    return -(-x//y)


def table():
    # As in strip.py, maintain exp(-j^2/d) and exp(-(2j+1)/d).
    assert 2*3141592653590*398942280401**2 < P**3 < 2*3141592653589*398942280402**2
    S = 10**40
    d = 2*Q*Q
    ratio = S - up(S,d) + S//(2*d*d) - up(S,6*d**3)
    end = 8*Q
    assert end**2*(up(S,24*d**4)+5)+end < S//P
    step, value = ratio*ratio//S, S
    density = []
    for _ in range(end+1):
        density.append(398942280401*value//S)
        value, ratio = value*ratio//S, ratio*step//S
    total = P*Q
    cdf = [P//2]
    for a,b in zip(density,density[1:]):
        total += a+b
        cdf.append(total//(2*Q))
    assert 8*3 + up(8*P,12*Q*Q) + 1 <= E
    return density,cdf


PHI,CDF = table()
assert PHI[-TAIL]+3 <= 2*7  # Mills at 7


def cdf(x):
    assert abs(x) < len(CDF)
    return CDF[x] if x >= 0 else P-CDF[-x]


def mass(a,b,upper):
    if b <= a:
        return 0
    return max(0,cdf(b)-cdf(a)+(2*E if upper else -2*E))


class Box(NamedTuple):
    """Closed interval on the 1/Q lattice."""
    lo: int
    hi: int

    def __add__(self,other):
        return Box(self.lo+other.lo,self.hi+other.hi)

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __sub__(self,other):
        return self + (-other)

    def __mul__(self,other):
        a,b,c,d = self.lo*other.lo,self.lo*other.hi,self.hi*other.lo,self.hi*other.hi
        return Box(min(a,b,c,d)//Q,up(max(a,b,c,d),Q))


def root(x):
    a = isqrt(int(Q*Q*x))
    return Box(a,a+1)


def minimum(a,b):
    return Box(min(a.lo,b.lo),min(a.hi,b.hi))


def maximum(a,b):
    return Box(max(a.lo,b.lo),max(a.hi,b.hi))


def load(padding):
    # Compute the caps with rational arithmetic, rounding only square roots.
    with open('wall_states.csv', newline='') as source:
        row = next(r for r in csv.DictReader(source) if r['name']=='d2_p69_i1030_1356')
    length = F(row['length'])
    assert padding >= 0
    assert length/2 <= F('.67') < 3*length/4
    caps = []
    for j,active in enumerate((1,3,2),1):
        x = length*j/4
        walls = {}
        for i in (1,2,3):
            a,b,m,wa,wb = (F(row[f'{k}{i}']) for k in ('a','b','m','wa','wb'))
            p = (x-a)/(b-a)
            if F(1,4) <= p <= F(3,4):
                q = (x-a)*(b-x)
                intercept = wa+p*(wb-wa)-q/2 + x*(length-x)/2
                assert m > 0
                r = root(q/(b-a))
                inv = root(length/(x*(length-x)))
                eps = padding*min(x,length-x)
                values = [(intercept+m*h/Q+delta)*t
                          for h in r for t in inv for delta in (-eps,eps)]
                walls[i] = Box(min(values)//1,-(-max(values)//1))
        assert all(walls[active].hi < w.lo for i,w in walls.items() if i != active)
        assert walls[active].lo > 0
        caps.append(walls[active])
    return length,caps


L,CAPS = load(F(0))
B = L**3/12
TAU = root(B/16)
CHILD = B*F(27,64)
CTAU = root(CHILD/16)
CG = CHILD*F(2,3)
CS = root(CG)
ZERO = Box(0,0)
BOTTOM = Box(TAIL,TAIL)
# For correlation rho, pair (1/sigma, rho/sigma), sigma^2=1-rho^2.
NEAR = (root(F(3,2)),root(F(1,2)))
FAR = (root(F(9,8)),root(F(1,8)))


def residual(cap,m,coeff,signal):
    alpha,beta = coeff
    return alpha*cap-beta*m-signal


def divide_sqrt3(x,upper):
    """Round x/sqrt(3) down (upper=False) or up (upper=True)."""
    y = isqrt(x*x//3)
    return (y+upper) if x >= 0 else (-y-(not upper))


def rectangle(low,high,edge,upper):
    """Conditional mass in two residual coordinates given a root winner.

    Either independent or correlation 1/2. BOTTOM denotes an infinite
    lower limit, truncated at -7 with the tail charged once per coordinate.
    """
    a,c = (v[not upper] for v in low)
    b,d = (v[upper] for v in high)
    assert min(a,b,c,d) >= TAIL
    tail = 4 if upper and low[0]==BOTTOM else 0
    if not edge:
        return mass(a,b,upper)*mass(c,d,upper) + tail*P
    total = 0
    for x in range(a,b,STEP):
        y = min(x+STEP,b)
        hi = divide_sqrt3(2*d-(x if upper else y),upper)
        if low[1]==BOTTOM:
            band = max(0,cdf(hi)+(E if upper else -E))
        else:
            lo = divide_sqrt3(2*c-(y if upper else x),not upper)
            band = mass(lo,hi,upper)
        total += mass(x,y,upper)*band
    return total + tail*P


def direct(caps,lower,upper):
    """Condition at site 2. Either no lower test or all contrasts >= lower."""
    sig = root(B*F(3,4))
    small = root(B*F(3,32))
    a = TAIL if lower is None else (lower-sig)[not upper]
    b = (caps[1]-sig)[upper]
    total = 2*P*P if upper and lower is None else 0
    for x in range(a,b,STEP):
        y = min(x+STEP,b)
        m = Box(x,y)+sig
        prod = mass(x,y,upper)
        for i in (0,2):
            hi = residual(caps[i],m,NEAR,small)[upper]
            if lower is None:
                prod *= max(0,cdf(hi)+(E if upper else -E))
            else:
                lo = residual(lower,m,NEAR,small)[not upper]
                prod *= mass(lo,hi,upper)
        total += prod
    return F(total,P**3)


def child(high,upper):
    """Joint shortfall of the nonforced child under both upper caps."""
    stop = rectangle([-CTAU-CS]*2,[minimum(h,-CS) for h in high],True,upper)
    total = 0
    for i in (0,1):
        end = high[i][upper]
        for x in range(-CS[upper],end,STEP):
            y = min(x+STEP,end)
            m = Box(x,y)+CS
            # The sibling has the same signal, so the winning test is W <= X.
            def strip(r,side):
                cap = min(high[1-i][side],y if side else x)
                hi = divide_sqrt3(2*cap-(x if side else y),side)
                low = (-r-CS)[not side]
                lo = divide_sqrt3(2*low-(y if side else x),not side)
                return mass(lo,hi,side)
            assert y <= 0  # on this row the capped child noises are negative
            abs_z = -y if upper else -x
            pay = min(CG,F(abs_z**2,Q**2))
            charge = CG*strip(maximum(m,CTAU),upper)-pay*strip(m,not upper)
            total += mass(x,y,upper)*max(0,charge)
    return (CHILD*F(7,16)*stop+total)/P**2


def winners(i,upper):
    edge = i!=1
    gain = B*(F(9,16) if edge else F(3,4))
    signal = root(gain)
    small = CS if edge else root(B*F(3,32))
    others = [(1,NEAR),(2-i,FAR)] if edge else [(0,NEAR),(2,NEAR)]
    prob = 0
    local = later = F(0)
    end = CAPS[i][upper]
    for x in range(0,end,STEP):
        y = min(x+STEP,end)
        m = Box(x,y)
        z = m-signal
        near = max(0,z.lo,-z.hi)
        far = max(-z.lo,z.hi)
        weight = (y-x)*(PHI[near]+3 if upper else PHI[far])
        high = [minimum((a-b)*m-small,residual(CAPS[j],m,(a,b),small))
                for j,(a,b) in others]
        def strip(r,side):
            low = [residual(-r,m,c,small) for j,c in others]
            return rectangle(low,high,edge,side)
        prob += weight*rectangle([BOTTOM]*2,high,edge,upper)
        payment = min(gain,F((near if upper else far)**2,Q**2))
        loss = gain*strip(maximum(m,TAU),upper)-payment*strip(m,not upper)
        local += weight*max(0,loss)
        if edge:
            later += weight*child(high,upper)
    return F(prob,Q*P**3),local/(Q*P**3),later/(Q*P)


def show(label,a,b):
    assert 0 <= a <= b
    print(label, int(a*10**9//1),int(-(-b*10**9//1)), flush=True)


def main():
    d = [direct(CAPS,None,k) for k in (False,True)]
    d0 = [direct([ZERO]*3,None,k) for k in (False,True)]
    stop = [direct([ZERO]*3,-TAU,k) for k in (False,True)]
    show('survival',*d)
    show('nonpositive',*d0)
    totals = []
    for k in (False,True):
        left,center,right = [winners(i,k) for i in range(3)]
        mass_sum = d0[k]+left[0]+center[0]+right[0]
        loss = B*F(7,16)*stop[k]+left[1]+center[1]+right[1]
        first = loss+CHILD*(left[0]+right[0])
        second = loss+left[2]+right[2]
        totals.append((mass_sum,B-first/d[not k],B-second/d[not k]))
    lo,hi = totals
    assert lo[0] <= d[1] and d[0] <= hi[0]
    show('winner sum',lo[0],hi[0])
    for depth in (1,2):
        show(f'depth {depth}',hi[depth],lo[depth])


if __name__ == '__main__':
    assert len(sys.argv) <= 2
    if len(sys.argv) == 2:
        _,CAPS = load(F(sys.argv[1]))
    main()
