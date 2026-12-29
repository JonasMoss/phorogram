"""Rational bounds for the two terms of (1) in notes/cart-witness.md.

Price the local payment only, without tips or descendants. The positive
floor assumes ties between opposite peaks have zero mass. The input
witness event must imply v > max(m,tau) throughout the specified band.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


@dataclass(frozen=True)
class Price:
    floor: F                 # lower bound with no witness
    winner: F                # signed contribution at the chosen price
    bonus: F                 # witness credit
    total: F                 # lower bound on the sum
    upper: F                 # upper bound on the same priced expression
    floor_upper: F
    winner_upper: F
    lam: F | None            # None after summing different bands


def sqrt_bounds(x):
    scale = 1 << 80
    lo = F(isqrt((x*scale**2)//1), scale)
    return lo, lo if lo*lo == x else lo+F(1,scale)


def endpoints(b, a, c, left, right):
    """Enclose (floor, ideal) for a<m<=c and shorter fraction in [left,right]."""
    if c is not None and c <= 0:
        return (9*b/16, b), (9*b/16, b)
    assert a is not None and a >= 0
    low, high = (3*b*s*(1-s) for s in (left,right))
    if c is not None and c*c <= b/16:
        return (F(0), low), (F(0), high)
    u, v = sqrt_bounds(low)[0], sqrt_bounds(high)[1]
    # Below tau the positive floor vanishes. Above tau, use distances
    # between the two intervals for m and sqrt(G).
    gap = max(F(0), a-v, u-c if c is not None else F(0))
    lower = min(low,gap**2) if a*a >= b/16 else F(0)
    start = max(a, sqrt_bounds(b/16)[0])
    upper = high if c is None else min(high,max(v-start,c-u)**2)
    return (lower,low), (upper,high)


def ranks(mass, witness, centers=()):
    """Sort band mass by decreasing shorter fraction, splitting atoms if needed."""
    lo, hi = map(F,mass)
    wl, wh = map(F,witness)
    assert 0 <= lo <= hi and 0 <= wl <= wh
    lo, wh = max(lo,wl), min(hi,wh)
    # A certified central mass p puts ranks below p inside the central
    # interval, ranks above p outside. Ignore null rank endpoints.
    cuts = {F(0),hi}
    centers = [tuple(map(F,center)) for center in centers]
    for s,l,h in centers:
        assert F(1,4) < s < F(1,2) and 0 <= l <= h
        lo = max(lo,l)
        cuts.update((l,min(hi,h)))
    assert lo <= hi
    cuts = sorted(cuts | {lo})
    rows = []
    for x,y in zip(cuts,cuts[1:]):
        left = max([F(1,4)] + [s for s,l,h in centers if y <= l])
        right = min([F(1,2)] + [s for s,l,h in centers if h <= x])
        assert left <= right
        rows.append((y-x,y <= lo,left,right))
    return rows,wl,wh


def layers(length, a, c, mass, witness, centers=()):
    """Price intervals for the ordered ranks in a height band."""
    b = F(length)**3/12
    a = None if a is None else F(a)
    c = None if c is None else F(c)
    assert b > 0 and (a is None or c is None or a < c)
    assert (c is not None and c <= 0) or (a is not None and a >= 0)
    rows,wl,wh = ranks(mass,witness,centers)
    return [(w,known,*endpoints(b,a,c,l,r)) for w,known,l,r in rows],wl,wh


def choose(rows, wl):
    """Maximize the band lower bound over all nonnegative constant prices."""
    # Each layer of weight w contributes w min(f,g-lam). On an optional
    # layer include the absent case by replacing the lower floor with 0.
    # Starting at wl, the slope drops by w at g-f.
    breaks = sorted((g-(f if present else 0),w)
                    for w,present,(f,g),_ in rows)
    lam = F(0)
    for d,w in breaks:
        if wl <= 0:
            break
        lam = d
        wl -= w
    assert wl <= 0
    return lam


def priced(rows, lam):
    for w,present,(f,g),(u,v) in rows:
        yield w,present,(f,min(f,g-lam)),(u,min(u,v-lam))


def price(length, a, c, mass, witness, centers=(), *, lam=None):
    """Raw costs times band mass. Use None for infinite endpoints, split at 0.

    mass and witness are (low,high) bounds in the same units. Optional
    (s,low,high) triples enclose mass in this band with shorter fraction
    >= s. Supply exact fractions or integers. Default to the best price
    for this lower estimate. In particular zero is always a candidate.
    """
    rows,wl,wh = layers(length,a,c,mass,witness,centers)
    lam = choose(rows,wl) if lam is None else F(lam)
    assert lam >= 0
    floor = winner = top = upper = F(0)
    for w,present,(f,t),(u,v) in priced(rows,lam):
        floor += w*f*present
        winner += w*(t if present else min(0,t))
        top += w*u
        upper += w*(v if present else max(0,v))
    return Price(floor,winner,lam*wl,winner+lam*wl,upper+lam*wh,top,upper,lam)


def ratio(rows, denominator, *, floor=False, upper=False, credit=F(0)):
    """Fill optional mass in increasing (or decreasing) payment order.

    For fixed total mass D this minimizes (or maximizes) the numerator
    after relaxing the order of optional ranks. On each linear piece the
    ratio is monotone or constant, so only endpoints need checking.
    """
    lo,hi = denominator
    mass = F(0)
    value = credit
    extra = []
    for w,present,low,high in rows:
        f,t = high if upper else low
        cost = f if floor else t
        if present:
            mass += w
            value += w*cost
        else:
            extra.append((cost,w))
    assert 0 < lo <= hi and mass <= hi
    candidates = []
    if lo <= mass:
        candidates.append(value/mass)
    for cost,w in sorted(extra,reverse=upper):
        if mass >= hi:
            break
        stop = min(mass+w,hi)
        if mass < lo <= stop:
            candidates.append((value+(lo-mass)*cost)/lo)
        value += (stop-mass)*cost
        mass = stop
        if mass >= lo:
            candidates.append(value/mass)
    assert candidates
    return (max if upper else min)(candidates)


def aggregate(length, bands, denominator=(1,1)):
    """Conditional raw costs for a full height partition in increasing order.

    Each row is (a,c,mass,witness[,centers]) as for price. The denominator
    encloses the sum of the actual band masses. The winner, floor and sum
    bounds are optimized separately over allowed total masses.
    """
    d = tuple(map(F,denominator))
    lo,hi = d
    assert 0 < lo <= hi
    rows = []
    low = high = F(0)
    end = None
    for i,band in enumerate(bands):
        assert band[0] == end and (i == 0 or end is not None)
        end = band[1]
        parts,wl,wh = layers(length,*band)
        lam = choose(parts,wl)
        low += lam*wl
        high += lam*wh
        rows.extend(priced(parts,lam))
    assert end is None
    return Price(ratio(rows,d,floor=True), ratio(rows,d), low/hi,
                 ratio(rows,d,credit=low), ratio(rows,d,credit=high,upper=True),
                 ratio(rows,d,floor=True,upper=True), ratio(rows,d,upper=True), None)


def height_fold(weights, steps):
    """Minimum signed sum for x[0] in [steps[0],1], then
    steps[i]*x[i-1] <= x[i] <= x[i-1]. See cart-walls.md.
    """
    if len(weights) != len(steps):
        raise ValueError("one multiplier per band")
    value = F(0)
    for w,r in zip(reversed(weights),reversed(steps)):
        if not 0 <= r <= 1:
            raise ValueError("invalid likelihood multiplier")
        value += F(w)
        value = min(value,F(r)*value)
    return value


def height_surplus(bands):
    """Unnormalized lower surplus for ordered walls at ONE winner location.

    Rows in increasing height order give (tight, loose, missed, low, high).
    The first two enclose band masses as pairs, missed bounds the loose
    noncrossing mass above. low is a signed surplus floor without a
    crossing, high with one. Returns a bound including the mass factor.
    """
    weights,steps = [],[]
    prev_a = prev_b = F(1)
    for tight,loose,missed,low,high in bands:
        a,A = map(F,tight)
        b,B = map(F,loose)
        c,d,e = map(F,(missed,low,high))
        if not (0 <= a <= A and 0 <= b <= B and a <= B and 0 <= c and d <= e):
            raise ValueError("inconsistent height bounds")
        if B == 0:
            continue
        # Lower bound on (a_i/b_i)/(a_{i-1}/b_{i-1}). After loss
        # of tight support only the upper multiplier remains available.
        steps.append(a*prev_b/(B*prev_a) if prev_a else F(0))
        prev_a,prev_b = A,b
        # Minimum of a piecewise linear function over the loose interval.
        weights.append(min(x*e-min(c,x)*(e-d) for x in (b,B,min(B,max(b,c)))))
    return height_fold(weights,steps)


def pointwise_limit():
    """Rational checks for large balanced nodes in the two-line obstruction."""
    from math import comb, factorial
    # Alternating bounds on exp(-x^2/2) and its integral through x=1/2.
    def factor(order, integrated):
        return sum(F((-1)**j,8**j*factorial(j)) /
                   (2*(2*j+1) if integrated else 1) for j in range(order+1))
    phi_lo = sqrt_bounds(F(10**10,2*31415926536))[0]
    phi_hi = sqrt_bounds(F(10**10,2*31415926535))[1]
    y = F(15,2)
    worst,least = [],[]
    for phi,order in [(phi_lo,9),(phi_hi,10)]:
        for cdf,other in [(phi_lo,9),(phi_hi,10)]:
            p = phi*factor(order,False)
            mom = [F(1,2)+cdf*factor(other,True),-p]
            for i in range(2,7):
                mom.append((i-1)*mom[i-2]-p/2**(i-1))
            def tilted(t):
                return sum(comb(4,i)*(-1/y)**i*mom[i+t] for i in range(5))
            worst.append(tilted(2)/tilted(0))
            least.append(tilted(0))
    assert max(worst)<F('1.201') and min(least)>F('.94')

    def tail(t):
        # exp(-t^2/2) via a lower partial sum for its reciprocal.
        den = sum((t*t/2)**i/factorial(i) for i in range(50))
        return F('.4')*(1+t/y)**4/(den*F('.94')*(t-4/(y+t)))
    assert F(2048,3)*tail(F(17,4))<F('.054')
    assert F(128**2,3)*tail(F(128,23))<F('.001')
    assert F(4*45**2,3)*tail(F(45,2))<F('.0001')
    # The crossing term on z >= -A/2 is at most 1000 A^6 exp(-A^2/2).
    assert F(1000*45**6*factorial(10),1)/F(45**2,2)**10<F('.0001')
    assert F('1.201')+F('.054')+F('.0002')<F('1.27')
    assert F('3.635')**3>48 and F('3.635')*F('12.57')<16*F('2.856')
    return max(worst),min(least)


def location_price(initial, bands):
    """Lower mean across locations under a tighter unknown wall.

    Each band supplies a positive lower bound for the loose mass BELOW
    that band and (loose upper mass, lower payment) by location. The
    initial price is valid under the tight law below the first band.
    """
    v = F(initial)
    for lower, cells in bands:
        den = F(lower)
        if den<=0:
            raise ValueError("positive starting mass required")
        num = den*v
        pairs = sorted((F(price),F(mass)) for mass,price in cells)
        for price,mass in pairs:
            if mass<0:
                raise ValueError("negative upper mass")
            if price*den<num:
                num += mass*price
                den += mass
        v = num/den
    return v


def joint_price(initial, mass, bands):
    """Sharp joint relaxation of (2) and (12) for a rectangular array.

    Each cell is an exact pair (loose mass, conditional price). Return the
    minimum, the initial density ratio and the attaining ratio array,
    normalized to have overall mass ratio one. See cart-walls.md (52).
    """
    v,den=F(initial),F(mass)
    rows=[[(F(b),F(d)) for b,d in row] for row in bands]
    n=len(rows[0]) if rows else 0
    if den<=0 or any(len(row)!=n for row in rows):
        raise ValueError('positive seed mass and a rectangular array required')
    balance=[F(0)]*n
    history=[]
    for row in rows:
        if any(b<0 for b,d in row):
            raise ValueError('negative mass')
        cells=[(b,d+s/b) for s,(b,d) in zip(balance,row) if b]
        v=location_price(v,[(den,cells)])
        balance=[max(F(0),s+b*(d-v)) for s,(b,d) in zip(balance,row)]
        den+=sum(b for b,d in row)
        history.append((den,balance))

    # Keep the next ratio on each column with a positive balance. Set
    # every other column to the preceding total ratio, solving for it.
    h=F(1)
    g=[F(0)]*n
    witness=[]
    for (den,balance),row in zip(reversed(history),reversed(rows)):
        active=[(b,y) for s,(b,d),y in zip(balance,row,g) if s>0]
        h=(den*h-sum(b*y for b,y in active))/(den-sum(b for b,y in active))
        g=[y if s>0 else h for s,y in zip(balance,g)]
        witness.append(g)
    return v,h,witness[::-1]


def _lower_hull(points):
    """Lower convex envelope, keeping extreme abscissae."""
    hull = []
    for x,y in sorted(points):
        if hull and hull[-1][0]==x:
            continue
        while len(hull)>=2:
            a,b = hull[-2]
            c,d = hull[-1]
            if (d-b)*(x-c)<(y-d)*(c-a):
                break
            hull.pop()
        hull.append((x,y))
    return hull


def retained_arm(curve, fraction):
    """Restrict a normalized child curve to an inherited upper test.

    The fraction is the mass passing this test under the child reference.
    Coordinates are retained probability and unnormalized payment.
    """
    a = F(fraction)
    rows = [(F(x),F(y)) for x,y in curve]
    if not 0<a<=1 or not rows or rows[0]!=(0,0) or rows[-1][0]!=1:
        raise ValueError("expected positive fraction and curve from (0,0) to mass 1")
    if any(x>=w for (x,_),(w,_) in zip(rows,rows[1:])):
        raise ValueError("mass coordinates must increase")
    result = []
    for (x,y),(w,z) in zip(rows,rows[1:]):
        result.append((x/a,y/a))
        if w>=a:
            result.append((F(1),(y+(a-x)*(z-y)/(w-x))/a))
            break
    return result


def retained_price(rows):
    """Exact convex lower curve for a finite pin law in cart-walls.md.

    Each row supplies (probability, local mean floor, left, right).
    The two arm curves must already be in the pin's normalization.
    """
    edges = []
    for probability,local,left,right in rows:
        p,d = F(probability),F(local)
        if p<0:
            raise ValueError("negative pin mass")
        if p==0:
            continue
        left = retained_arm(left,1)
        right = retained_arm(right,1)
        hull = _lower_hull((x*y,x*y*d+y*l+x*r) for x,l in left for y,r in right)
        for (x,v),(z,w) in zip(hull,hull[1:]):
            edges.append(((w-v)/(z-x),p*(z-x)))
    x = y = F(0)
    curve = [(x,y)]
    for slope,width in sorted(edges):
        x += width
        y += slope*width
        curve.append((x,y))
    if x!=1:
        raise ValueError("pin masses must sum to one")
    return _lower_hull(curve)


def retained_overlap():
    """Uniform mass lost beyond the search in cart-walls.md.

    Use the increasing-slope estimate after Brownian time inversion.
    Every exponent is rounded down with rational arithmetic.
    """
    from math import factorial
    def lo(x):
        return sqrt_bounds(F(x))[0]
    def hi(x):
        return sqrt_bounds(F(x))[1]
    # Older-ceiling concavity test through 3/4 and slope at infinity.
    assert 1/hi('2.5')+1/hi(F(4)+F(7,4)*F(3,2))>1
    # rho >= kx at x=3/4 across the stated range.
    assert F(2,5)/(F(2,5)+F(7,9))>F(7,16)**2
    threshold = 1/(hi('.5')+hi('1.5'))
    assert threshold>F('.5176')
    rows = []
    for num,height in [(442,17),(445,39),(450,71),(455,117),(460,208)]:
        ratio = F(num,1000)
        cut = 4*ratio**2/(1+ratio**4)
        duration = 1/(1-cut)-4
        base = lo('1.5')*(1/(hi('.5')+hi('1.1'))-ratio)
        gap = lo(3)*(base-F(1,8))
        slope = lo(F(5,12))*(threshold-ratio)-F(1,32)
        assert 0<duration and 0<slope and duration*slope<gap
        exponent = height**2*(gap+slope*duration)**2/(2*duration)
        units = exponent*1000//1
        assert sum(F(units,1000)**j/factorial(j) for j in range(30))>10000
        rows.append((num,height,units))
    return rows


def shifted_price(bands):
    """Minimum in (26) of cart-walls.md for first ratio integral one.

    Rows (c,a,b) in increasing height order give the surplus floor,
    full-law increment, and loss coefficient. There is no increment
    on the first row since the preceding integral is unavailable.
    """
    if not bands:
        raise ValueError("empty height range")
    v = F(0)
    steps = []
    for i in reversed(range(len(bands))):
        c,a,b = map(F,bands[i])
        if a<0 or b<0 or (i==0 and (a or b)):
            raise ValueError("invalid shifted coefficients")
        v += c
        if i:
            kink = b/(a+b) if a+b else F(0)
            v,t = min((F(0),F(0)),(kink*v,kink),(v+a,F(1)))
            steps.append(t)
    x = [F(1)]
    for t in reversed(steps):
        x.append(x[-1]*t)
    return v,x


def _height_terms(width, base, arms):
    """Affine pieces of width times the right side of (27)."""
    width,base=F(width),F(base)
    if width<=0:
        raise ValueError("invalid height strip")
    terms=[(width*base,F(0))]
    for a,b in arms:
        a,b=F(a),F(b)
        if min(a,b)<0:
            raise ValueError("invalid height strip")
        terms=[piece for c,d in terms for piece in ((c+width*a,d),(c,d+width*b))]
    return terms


def height_rate(bands, start=0):
    """Largest piecewise linear surplus at the knots of (27), or None.

    Each row is (width, base, arms), with (absolute, slope) in arms.
    Both endpoints must satisfy every affine upper bound on the rate.
    """
    knots=[F(start)]
    if start<0:
        raise ValueError("negative initial surplus")
    for band in bands:
        terms=_height_terms(*band)
        x=knots[-1]
        lo,hi=F(0),min(x+c+d*x for c,d in terms)
        for c,d in terms:
            # (1-d)*y <= x+c with width absorbed in the coefficients.
            left,right=1-d,x+c
            if left>0:
                hi=min(hi,right/left)
            elif left<0:
                lo=max(lo,right/left)
            elif right<0:
                return None
        if lo>hi:
            return None
        knots.append(hi)
    return knots


def height_bracket(bands, start=0, *, whole=False):
    """Enclose the maximal trajectory for piecewise constant data of (27).

    Allow negative values to diagnose failure of the nonnegativity test.
    On each band explicit and implicit Euler bracket the exact endpoint.
    With whole=True round both endpoints outwards to integers at each knot.
    """
    knots=[(F(start),F(start))]
    for band in bands:
        terms=_height_terms(*band)
        if any(d>=1 for c,d in terms):
            raise ValueError("subdivide the strip")

        def euler(x):
            explicit=min(x+c+d*x for c,d in terms)
            implicit=min((x+c)/(1-d) for c,d in terms)
            return explicit,implicit

        lo,hi=knots[-1]
        lo,hi=min(euler(lo)),max(euler(hi))
        if whole:
            lo,hi=F(lo//1),F(-((-hi)//1))
        knots.append((lo,hi))
    return knots


def height_prefix(width, bases):
    """Enclose discounted prefixes of c in (27) in units of first-band mass.

    Equal strips only. A strictly negative upper bound rules out these
    coefficients even before the reference child means are evaluated.
    """
    x=F(1033,1000)*F(width)
    if not 0<x<=1:
        raise ValueError("use narrower positive strips")
    term=total=F(1)
    for k in range(1,25):
        term*=-x/k
        total+=term
    # Odd and even alternating sums at orders 23 and 24.
    ratio_lo,ratio_hi=total-term,total
    weight_lo=weight_hi=F(1)
    lo=hi=F(0)
    scale=1<<96
    result=[]
    for c in map(F,bases):
        lo+=min(c*weight_lo,c*weight_hi)
        hi+=max(c*weight_lo,c*weight_hi)
        result.append((lo,hi))
        weight_lo=F((scale*weight_lo*ratio_lo)//1,scale)
        weight_hi=F(-((-scale*weight_hi*ratio_hi)//1),scale)
    return result


def pressure_data(lines):
    """Integer inputs for the two location cells in cart-walls.md, parent 1368."""
    boxes={36:[],37:[]}
    for line in lines:
        j,step,cap,f,b,e,h,k=map(int,line.split())
        assert step==len(boxes[j])-129
        assert 0<=f<=b and min(cap,e,h,k)>=0
        boxes[j].append((cap,f,b,e,h,k))
    assert all(len(rows)==193 for rows in boxes.values())
    return boxes


def pressure_bands(j, rows, price, *, credit=True):
    """Scale S by the common mass unit and price it in millionths."""
    p=F(1,4)+F(j,128)**2
    q=F(3,4)-F(j+1,128)**2
    def charge(r):
        b=(F(1369,192)*(1-r))**3/12
        return 10**6*b*F(153,70)*sqrt_bounds(F(22,56)/r)[1]
    left,right=charge(q),charge(p)
    for cap,f,b,e,h,k in rows:
        assert 0<=price<=cap
        c=(e-price)*(f if e>=price else b)
        arms=[(f*h,h/left),(f*k,k/right)] if credit else []
        yield F(1,32),c,arms


def budget_price(initial, mass, knots, bands):
    """Check (56) exactly for piecewise affine prices and balances.

    Each knot gives (price, balances). Each band gives (width, lower
    mass at left, lower mass at right, cells). The two mass bounds must
    interpolate to a lower bound on the whole band. Each cell gives
    (F, B, e, terms) as in (17), then (absolute, slope) for each term
    of (27), all in density units per height, including location width.
    """
    mass,initial=F(mass),F(initial)
    rows=[(F(v),list(map(F,s))) for v,s in knots]
    if mass<=0 or not rows or len(rows)!=len(bands)+1:
        raise ValueError("positive mass and one more knot than bands required")
    width=len(rows[0][1])
    if any(v<0 or len(s)!=width or any(x<0 for x in s) for v,s in rows):
        raise ValueError("invalid price or balance")
    if sum(rows[0][1])>mass*(initial-rows[0][0]):
        raise ValueError("unfunded initial balances")
    for (v,s),(w,t),(delta,left,right,cells) in zip(rows,rows[1:],bands):
        delta,left,right=map(F,(delta,left,right))
        if v<w or delta<=0 or min(left,right)<0 or len(cells)!=width:
            raise ValueError("invalid band or price increase")
        need=[F(0),F(0)]
        for a,b,(f,u,e,terms) in zip(s,t,cells):
            f,u,e=map(F,(f,u,e))
            arms=[(F(x),F(y)) for x,y in terms]
            if f<0 or f>u or any(min(x,y)<0 for x,y in arms):
                raise ValueError("invalid atom or rate")
            for j,(p,z) in enumerate(((v,a),(w,b))):
                base=min(f*(e-p),u*(e-p))
                rate=sum(min(x,y*z) for x,y in arms)
                need[j]+=max(0,b-a-delta*(base+rate))
        if need[0]>left*(v-w) or need[1]>right*(v-w):
            raise ValueError("insufficient fall in price")
    return rows[-1][0]
