"""Rational polygons, quadrature data and sign certificates for the four contact examples.

Build contact_sum.cpp first. See notes/cart-contact-sign.md for the error proof.
All interval endpoints before final printing use integers or fractions.
"""
import argparse
import csv
from fractions import Fraction as F
from functools import cache
from io import StringIO
from math import comb, isqrt
from pathlib import Path
import subprocess

Q = 1 << 54                   # units per one in the summation
T = 1 << 160                  # precision for algebraic data
ORDER = 16
BOTTOM = -7
ERROR = F(1, 10**10)          # joint finite-panel and omitted-tail allowance
PI = F(314159265358979323846, 10**20)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def root(x):
    # Return the lower endpoint. One more unit always suffices.
    return isqrt(floor(x*T*T))


def legendre(z):
    """P_n(2z/T-1) multiplied by T**n, using the shifted coefficients."""
    return sum((-1)**(ORDER-i)*comb(ORDER, i)*comb(ORDER+i, i)*z**i*T**(ORDER-i)
               for i in range(ORDER+1))


@cache
def rule():
    # Find all roots by sign changes, then bound the derivative and
    # shifted Gauss weights 1/(x(1-x)P'(x)^2) on the isolating intervals.
    data = []
    for i in range(256):
        a, b = T*i//256, T*(i+1)//256
        if legendre(a)*legendre(b) >= 0:
            continue
        while b-a > 1:
            mid = (a+b)//2
            if legendre(a)*legendre(mid) < 0:
                b = mid
            else:
                a = mid
        assert legendre(a)*legendre(b) < 0
        x, y = F(a,T), F(b,T)
        low = high = 0
        for j in range(1,ORDER+1):
            c = (-1)**(ORDER-j)*j*comb(ORDER,j)*comb(ORDER+j,j)
            low += c*(x if c > 0 else y)**(j-1)
            high += c*(y if c > 0 else x)**(j-1)
        assert low*high > 0
        lower = 1/(y*(1-x)*max(low**2,high**2))
        upper = 1/(x*(1-y)*min(low**2,high**2))
        data.append((a, floor(lower*T), ceil(upper*T)))
    assert len(data) == ORDER
    return data


@cache
def table():
    # Each 10-bit chunk of the exponent uses the lower Taylor bound
    # for its unit, then multiply down at scale T before converting to Q.
    entries = []
    for j in range(6):
        x = F(1 << (10*j), Q)
        assert x <= F(1,16)
        term = approx = F(1)
        for i in range(1,32):
            term *= -x/i
            approx += term
        assert -term*x/32 < F(1,T)
        base = floor(T*approx)
        value = T
        for _ in range(1024):
            entries.append(value*Q//T)
            value = value*base//T
    assert 1024*3*Q < T
    return ' '.join(map(str,entries))+'\n'


class Wall:
    def __init__(self, a, b, m, wa, wb, pin=None):
        self.a, self.b, self.m, self.wa, self.wb = a, b, m, wa, wb
        self.edges = (3*a+b)/4, (a+3*b)/4
        self.pin = pin
        # r^2 >= 3(b-a)/16 on the middle half, hence 0 <= W'' <= 1.
        assert 0 <= m and m*m <= 16*(3*(b-a)/16)**3
        self.shift = (F(0),F(0))
        if pin is not None:
            assert self.active(pin)
            self.shift = self.raw(pin)
            assert max(map(abs,self.shift)) < F(1,10**12)

    def active(self, x):
        return self.edges[0] <= x <= self.edges[1]

    def raw(self, x):
        assert self.active(x)
        q = (x-self.a)*(self.b-x)
        c = self.wa+(self.wb-self.wa)*(x-self.a)/(self.b-self.a)-q/2
        r = root(q/(self.b-self.a))
        return c+self.m*r/T, c+self.m*(r+1)/T

    def at(self, x):
        if x == self.pin:
            return F(0),F(0)
        u,v = self.raw(x)
        return u-self.shift[1], v-self.shift[0]


def walls_for(row, max_length=F(9,4)):
    length = F(row['length'])
    walls = []
    for i,pin in zip('123',(F(0),length,None)):
        if row['a'+i]:
            data = [F(row[k+i]) for k in ('a','b','m','wa','wb')]
            walls.append(Wall(*data,pin))
    assert 1 <= length <= max_length
    for end in (F(0),length):
        contact, = [w for w in walls if w.pin == end]
        assert contact.edges[0] < end < contact.edges[1]
        assert all(w.at(end)[0] > 0 for w in walls if w != contact and w.active(end))
    return length, walls, walls+[Wall(F(0),length,F(0),F(0),F(0))]


def knots(length, both, n):
    edges = sorted({F(0),length,*(x for w in both for x in w.edges if 0 < x < length)})
    times = []
    for a,b in zip(edges,edges[1:]):
        count = max(1,round(n*(b-a)/length))
        times.extend(a+(b-a)*j/count for j in range(count))
    return times+[length]


def barriers(times, walls, grid):
    """Pairs of exact lower/upper polygons in Q units. A jump has two limits."""
    low, high = [], []
    for a,b in zip(times,times[1:]):
        h = b-a
        if grid:
            pairs = [list(w.at(x) for w in walls if w.active(x)) for x in (a,b)]
            low.append((h,*(floor(Q*min(u for u,v in side)) for side in pairs)))
            high.append((h,*(ceil(Q*min(v for u,v in side)) for side in pairs)))
            continue
        active = [w for w in walls if w.active((a+b)/2)]
        assert active
        ends = [(w.at(a),w.at(b)) for w in active]
        l = min(x[0] for x,y in ends)
        r = min(y[0] for x,y in ends)
        mid = (l+r)/2-h*h/4
        low.extend([(h/2,floor(Q*l),floor(Q*mid)), (h/2,floor(Q*mid),floor(Q*r))])
        # On each half use the chord of a wall selected at its nearer end.
        l,r1 = min((x[1],y[1]) for x,y in ends)
        r,l1 = min((y[1],x[1]) for x,y in ends)
        mid = max(l+r1,l1+r)/2
        high.extend([(h/2,ceil(Q*l),ceil(Q*mid)), (h/2,ceil(Q*mid),ceil(Q*r))])
    return low,high


def panels(out, top, h, bottom=None):
    # Composite shifted Gauss-Legendre rule. Every node and weight lies
    # within one unit above the integer sent to the summation program.
    knots = bottom is not None
    if not knots:
        bottom = BOTTOM*Q
    elif bottom >= top:
        print(0,bottom,file=out)
        return
    span = top-bottom
    count = isqrt(floor(F(span*span,Q*Q)/h))+1
    assert 0 < span <= (22 if knots else 8)*Q and F(span*span,Q*Q) <= h*count*count
    print(ORDER*count,*([bottom] if knots else []),file=out)
    den = T*count
    local = []
    for a,wl,wu in rule():
        weight = span*wl//den
        assert span*wu <= (weight+1)*den
        local.append((a*span,weight))
    previous = bottom
    for j in range(count):
        for d,weight in local:
            u = j*span*T+d
            x = u//den
            assert u+span <= (x+1)*den
            assert previous < bottom+x < top
            previous = bottom+x
            print(previous,weight,file=out)


def encode(out, poly, grid, upper, bottoms=None):
    knots = bottoms is not None
    full = (22 if knots else 8)*Q
    limit = 11*Q if knots else Q
    assert 3 <= len(poly) <= 300
    assert poly[0][1] == poly[-1][2] == 0
    length = sum(h for h,l,r in poly)
    if knots:
        assert not grid and len(bottoms)==len(poly)-1 and 2 <= length <= 5
        assert all(-limit <= y <= limit for y in bottoms)
    else:
        assert length+poly[0][0]+poly[-1][0] <= F(5,2) or grid
    print(len(poly),2 if knots else int(grid),int(upper),file=out)
    for i,(h,l,r) in enumerate(poly):
        first, last = i == 0, i == len(poly)-1
        assert F(1,2048) <= h <= F(1,4) and max(abs(l),abs(r)) <= limit
        if not grid:
            assert (1 if knots else 16)*(l-r)**2 <= h*Q*Q
        if first or last:
            assert h >= F(1,512)
        p,q = h.numerator, h.denominator
        assert p <= 2048 and q <= 2**20
        # Normal density multiplier and a band containing every distance
        # whose free exponential could exceed exp(-40).
        if upper:
            norm = ceil(F((root(1/(2*PI*h))+1)*Q,T))
        else:
            norm = root(1/(2*(PI+F(1,10**20))*h))*Q//T
        band = full if first or last else isqrt(floor(80*h*Q*Q))+2
        print(p,q,l,r,norm,band,end=' ',file=out)
        if last:
            print(1,*([-limit] if knots else []),0,Q,file=out)
        else:
            h2,l2,_ = poly[i+1]
            panels(out,min(r,l2),min(h,h2),bottoms[i] if knots else None)


def evaluate(binary, jobs):
    out = StringIO()
    out.write(table())
    for (lower,upper),grid in jobs:
        encode(out,lower,grid,False)
        encode(out,upper,grid,True)
    raw = subprocess.check_output([binary],input=out.getvalue(),text=True)
    values = [F(int(x),Q) for x in raw.splitlines()]
    assert len(values) == 2*len(jobs)
    results = []
    for lo,hi in zip(values[::2],values[1::2]):
        assert 0 < lo <= hi
        results.append((lo-ERROR,hi+ERROR))
    return results


def ratio(d,a):
    assert 0 < d[0] <= d[1] and 0 < a[0] <= a[1] <= d[1]
    return max(0,1-a[1]/d[0]), 1-a[0]/d[1]


def checks(binary):
    # Machin's formula and alternating lower and upper sums.
    def atan(x,n):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
    assert PI < 16*atan(F(1,5),20)-4*atan(F(1,239),21)
    assert 16*atan(F(1,5),21)-4*atan(F(1,239),20) < PI+F(1,10**20)
    assert F(27,10)**40 > Q
    # See the one-variable error and contact-tail estimates in the note.
    gauss = F(1,(2*ORDER+1)*comb(2*ORDER,ORDER)**2*2**(2*ORDER))
    single = 8*4000*10**7*gauss
    assert (70+single)*(1+single)**300 < 100
    tail = 36*512/F(27,10)**39
    assert 300*100**2*single+tail < ERROR
    # For a zero ceiling the double entrance density is 2 phi_1(0).
    # Discrete monitoring has probability 1/8 by cyclic exchangeability.
    flat = [(F(1,8),0,0)]*8
    continuous,grid = evaluate(binary,[((flat,flat),g) for g in (False,True)])
    for (lo,hi),c in ((continuous,2),(grid,F(1,8))):
        assert 0 < lo and 2*(PI+F(1,10**20))*lo**2 < c**2 < 2*PI*hi**2


def run(binary, row, n):
    length,walls,both = walls_for(row)
    times = knots(length,both,n)
    grid = [length*i/16 for i in range(17)]
    assert times[1]/2 <= F(1,8) and (length-times[-2])/2 <= F(1,8)
    d,a,dg,ag = evaluate(binary,[(barriers(t,w,g),g)
                                 for t,g in ((times,False),(grid,True)) for w in (walls,both)])
    pos,discrete = ratio(d,a),ratio(dg,ag)
    assert pos[1] < discrete[0]
    # At eighty checkpoints the conditional chance of staying in the
    # narrow strip is bounded by the width times a free density at each step.
    strip = 9800*(80*length**3/(768*PI))**40/d[0]
    assert strip < F(1,10**12)
    bias = length**3/12
    stop = bias*(1-pos[1]-7*strip/16),bias*(1-pos[0])
    assert stop[0] > bias*(1-discrete[0])
    values = []
    for lo,hi in (d,a,pos,discrete,stop):
        assert 0 < lo <= hi
        values.extend((floor(10**12*lo),ceil(10**12*hi)))
    print(row['name'],n,len(times)*2-2,*values,sep=',',flush=True)


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary')
    parser.add_argument('--n',type=int,choices=[64,128],default=128)
    parser.add_argument('--path',type=int,choices=[4,29,69,1346])
    args = parser.parse_args()
    checks(args.binary)
    print('name,n,segments,D_lo,D_hi,A_lo,A_hi,pos_lo,pos_hi,grid_lo,grid_hi,stop_lo,stop_hi')
    with Path(__file__).with_name('wall_states.csv').open() as source:
        for r in csv.DictReader(source):
            if args.path is None or f'_p{args.path}_' in r['name']:
                run(args.binary,r,args.n)


if __name__ == '__main__':
    main()
