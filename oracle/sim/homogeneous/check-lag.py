"""Rational checks for the lag and jump test in bin-response.md."""
from fractions import Fraction as Q
from math import comb, isqrt, factorial
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')


def charge(c, variance, r):
    # Upper bound E(r^2 - (c+sZ)^2)_+, s=sqrt(variance).
    scale = 10**9
    s = Q(isqrt(int(variance*scale**2)), scale)
    assert s > 0 and c > r > 0
    a, b = (c-r)/s, (c+r)/s
    assert 0 < a < b < 11

    # Integrate the degree 240 Taylor upper bound in z^2/2.
    def primitive(x):
        v = 0
        for j in range(240, -1, -1):
            w = (r*r-c*c)/(2*j+1)+2*c*s*x/(2*j+2)-s*s*x*x/(2*j+3)
            v = w-v*x*x/(2*(j+1))
        return x*v

    # Rounding s down costs at most 2r / scale since E|Z| < 1.
    density = Q('.398942281')
    assert density**2 * 2 * Q('3.14159265') > 1
    val = density*(primitive(b)-primitive(a))+2*r/scale
    return Q(-(-val*scale//1), scale)


def gap_charge(variance, y):
    # Upper bound E(-y-S)_+^2 by rounding the standard deviation up.
    scale = 10**9
    sd = Q(isqrt(int(variance*scale**2))+1, scale)
    x = y/sd
    assert 0 < x < 4
    e = mass = 0
    for i in range(49, -1, -1):
        e = 1-e*x*x/(2*(i+1))
        mass = Q(1, 2*i+1)-mass*x*x/(2*(i+1))
    density = Q('.3989422')
    assert 2*Q('3.141593')*density**2 < 1 and min(mass,e) > 0
    v = (sd**2+y*y)*(Q(1,2)-density*x*mass)-sd*y*density*e
    return Q(-(-v*scale//1), scale)


def half_covariances(d, filters):
    def triangle(i, j, u):
        shifts = [(-1,1), (0,-2), (1,1)]
        return sum(a*b*max(0,u+x*i+y*j)**3 for x,a in shifts
                   for y,b in shifts)/(6*i*i*j*j)

    def cov(u):
        return sum(a*b*triangle(i,j,u) for i,a in filters for j,b in filters)

    return tuple(cov(i*d/2) for i in range(5))


def paired_gain(d, l0, rho, k, cap, variance):
    # Covariances of k*DH on the half-lag grid.
    b0,b1,b2,b3,b4 = half_covariances(d, [(d,rho), (l0,1-rho)])
    c0, c1, c2 = k*k*2*(b0-b2), k*k*(b1-b3), k*k*(2*b2-b0-b4)
    assert c0 == variance
    scale = 10**9
    def root(x):
        return isqrt(int(x*scale**2))
    a, b = root((3*c0+c2-4*c1)/2), root((c0-c2)/2)
    # First quadrant in two sectors, t = tan(angle) in [0,1].
    n = 256
    total = 0
    for x,y in [(a,b), (b,a)]:
        for i in range(n):
            r = max(0, x*n-(y+1)*(i+1), y*i-(x+1)*n)
            if not r:
                continue
            den = n*n+(i+1)**2
            q = Q(r*r, 2*scale**2*den)
            v = 1
            for j in range(12,0,-1):
                v = 1+cap*v/(q*j)
            total += (q*(1-1/v)*n*scale//den)
    return 2*Q(total,scale)/Q('3.141593')


def kernels(d, l, t):
    # The two scalar products with multipliers A^2 and D*D/6.
    x, y = sorted((l, t))
    h = max(Q(0), d+x-y)
    den = (x*y)**2
    a = 1/y-x/(3*y*y)-(x*d*d/6-d**3/30-h**5/(60*d*d))/den
    b = (x*d*d-d**3/3-h**3/6)/(3*den)
    return a, b


def bernstein(f, a, b, n=7):
    # Interpolate from n+1 equidistant nodes on [a,b].
    p = [Q(0)]*(n+1)
    for i in range(n+1):
        v = [f(a+(b-a)*i/n)]
        for j in range(n+1):
            if i == j:
                continue
            v = [(r*(n-j)-s*j)/(i-j) for r,s in zip([0]+v, v+[0])]
        p = [r+s for r,s in zip(p,v)]
    return [x/comb(n,i) for i,x in enumerate(p)]


def positive(f, a, b, depth=14):
    if min(bernstein(f,a,b)) > 0:
        return
    assert depth > 0, (a,b)
    m = (a+b)/2
    positive(f,a,m,depth-1)
    positive(f,m,b,depth-1)


def check(d, target, l0, rho, k, weight, a, t, r, c, level, h, cap):
    assert 0 < d <= a and l0 > d and t > 0
    assert 0 < rho < 1 and 0 < weight < 1 and k > 0
    assert 0 < level < d and h > 0 and cap > 0
    q = (1-weight)*d/6

    def averages(l):
        x,y = kernels(d,l,d)
        u,v = kernels(d,l,l0)
        return rho*x+(1-rho)*u, rho*y+(1-rho)*v

    x,y = averages(d)
    u,v = averages(l0)
    aa, bb = rho*x+(1-rho)*u, rho*y+(1-rho)*v
    penalty = charge(c, 6*k*k*bb, r)
    gain = paired_gain(d, l0, rho, k, cap, 6*k*k*bb)
    cost = gap_charge(6*bb, level)/(2*h)

    def test(l):
        av, bv = averages(l)
        j = ((r*r-cap)*(1-d/l)+gain-penalty-(d-c)**2)/6 + 2*k*bv-k*k*bb
        m = 2*a-a*a/l + max(Q(0),l+d-2*a)**2/(2*l*(1+1/(t*d))) + t*l*l/12
        lower = 2*av-aa+d*d/12+weight*j+q*(m-d)
        gap = l-d
        den = 1+h*gap**2/(5*d*d)
        ramp = (1-level/d)**2*gap**3/(12*l*den)
        return den*l*l*(lower+ramp-cost-(1+q*t)*target)

    points = sorted({d, 2*d, 2*a-d, l0, max(d,l0-d), l0+d})
    for x,y in zip(points,points[1:]):
        positive(test,x,y)

    def reciprocal(z):
        return z**6*test(1/z) if z else q*t*h/(60*d*d)

    positive(reciprocal,Q(0),1/points[-1])
    print("Lag bound: floor, risk", d, target, flush=True)


# d, target, l0, rho, k, weight, a, t, r, c, level, h, cap
for row in [
    '1.552 .581 3.40643 .54185 .62958 .9885 1.71156 .87182 1.42251 1.75682 .45716 2.04484 .01882',
    '1.6 0.589 3.426785 0.560922 0.647072 0.992378 1.727907 0.972717 1.428234 1.791798 0.486412 2.10188 0.021695',
    '1.7 0.606 3.575111 0.614248 0.682752 0.995759 1.812089 1.107689 1.440599 1.867611 0.558292 2.26044 0.029445',
    '1.8 0.626 3.70105 0.662546 0.718702 0.998027 1.882665 1.38126 1.44901 1.94469 0.62544 2.419574 0.038898',
    '1.9 0.647 3.84161 0.709878 0.754273 0.999183 1.955402 1.893862 1.454866 2.023663 0.69096 2.596003 0.050453',
    '2 0.669 4.000763 0.755597 0.789066 0.999728 2.032598 3.034873 1.458804 2.104604 0.756276 2.781011 0.064287',
    '2.1 0.693 4.18971 0.799555 0.822755 0.999908 2.102171 4.925122 1.461231 2.187488 0.820356 2.99707 0.080583',
    '2.2 0.719 4.436004 0.841173 0.855496 0.999951 2.200319 5.045965 1.4623 2.272231 0.882355 3.243744 0.099594',
    '2.3 0.747 4.748711 0.87765 0.887439 0.999999 2.3 1.0 1.463405 2.358931 0.976302 3.033612 0.120993',
    '2.4 0.776 5.290148 0.912689 0.917574 0.999999 2.4 1.0 1.462461 2.447127 1.029806 3.378751 0.145757',
    '2.5 0.808 6.168442 0.941287 0.946516 0.999999 2.5 1.0 1.460812 2.536938 1.083065 3.746781 0.173522',
]:
    check(*map(Q,row.split()))


# One continuous test through the gap and both adjacent plateaux.
@lru_cache(None)
def moments(z):
    # Integrals of 1 and x against exp(-x^2/2) from 0 to z.
    assert 0 <= z <= 6
    a, b, v = Q(1), Q(1), Q(1)
    for i in range(1, 101):
        v *= -z*z/(2*i)
        a += v/(2*i+1)
        b += v
    scale = 10**18
    return tuple(Q(x*scale//1+k, scale) for k,x in
                 [(0,z*(a-v/201)), (1,z*a), (0,1-b), (1,1-b+v)])


def common_charge(var, k, c, r, y, h, yp, hp, n):
    assert 0 < k <= 1 and 0 < var < 1 and 0 < r < c < 4
    assert min(y,yp) >= 0 and min(h,hp) >= Q(1,10)
    scale = 10**10
    sd = Q(isqrt(int(scale**2*var)),scale)
    up = sd+Q(1,scale)

    def value(z):
        low = max(0, c-k*up*z, k*sd*z-c)
        gap = (r*r-low**2)/6+max(0,up*z-y)**2/(2*h)
        plateau = max(0,(1-k)*up*z-yp)**2/(2*hp)
        return max(gap,plateau)

    total = 0
    a,b,u,v = moments(Q(0))
    left = value(Q(0))
    for i in range(1,6*n+1):
        z = Q(i,n)
        A,B,U,V = moments(z)
        right = value(z)
        total += left*(i*(B-a)-n*(U-v))+right*(n*(V-u)-(i-1)*(A-b))
        a,b,u,v,left = A,B,U,V,right
    density = Q('.398942281')
    assert density**2 * 2 * Q('3.14159265') > 1
    # Add curvature allowance and the normal tail.
    assert 10*Q(37,6)*density*(1-u) < Q(1,10**6)
    cost = total*density+Q(1,24*n*n)+Q(1,10**6)
    return Q(int(scale*cost)+1,scale)


def normal_mesh(start, stop, rate):
    # Integrate linear basis functions against exp(-u^2/2). Keep separate
    # contributions on either side of a jump when a boundary is off-grid.
    interior = {Q(i,rate) for i in range(-6*rate+1,6*rate)}
    nodes = [start] + sorted(x for x in interior if start < x < stop) + [stop]
    weights = [0]*len(nodes)

    def primitive(x):
        a,b,c,d = moments(abs(x))
        return (a,b,c,d) if x >= 0 else (-b,-a,c,d)

    for i,(a,b) in enumerate(zip(nodes,nodes[1:])):
        al,au,cl,cu = primitive(a)
        bl,bu,dl,du = primitive(b)
        # m and j enclose the zeroth and first moments on [a,b].
        m = bl-au, bu-al
        j = dl-cu, du-cl
        weights[i] += (max(b*m[0],b*m[1])-j[0])/(b-a)
        weights[i+1] += (j[1]-min(a*m[0],a*m[1]))/(b-a)
    assert min(weights) >= 0
    scale = 10**9
    return [(x,Q(int(scale*w)+1,scale)) for x,w in zip(nodes,weights)]


def joint_charge(var_w, cov, var, k, c, r, y, h, yp, hp, z, cap):
    # X = sd*u is the jump filter, W = gamma*u + eta*s the average filter.
    assert 0 < var_w < 1 and 0 < var < 1 and 0 < cov**2 < var*var_w
    assert cov > 0 and 0 < k <= 1 and 0 < r < c < 4
    assert min(y,yp) >= 0 and min(h,hp) >= Q(1,10) and 0 < cap < 1
    scale = 10**9

    def root(t):
        return Q(isqrt(int(t*scale**2)),scale)

    sd = root(var)
    gamma = root(cov**2/var)
    eta = root(var_w-cov**2/var)
    err = Q(12,scale)
    rate = 128
    total = 0
    snodes = normal_mesh(Q(-6),Q(6),6)
    for first,last,bonus in [(Q(-6),-z,Q(0)), (-z,Q(6),cap)]:
        for u,pu in normal_mesh(first,last,rate):
            kx = k*sd*u
            low = max(0,abs(c+kx)-err)
            gap = (r*r-low**2)/6+bonus
            for s,ps in snodes:
                w = gamma*u+eta*s-err
                g = gap+max(0,-w-y)**2/(2*h)
                f = max(0,kx+err-w-yp)**2/(2*hp)
                total += pu*ps*max(f,g)
    density = Q('.398942281')
    assert density**2 * 2 * Q('3.14159265') > 1
    # Outside the square C <= 21*(u^2+s^2). Union bound and Mills' inequality.
    assert 4*21*Q(38,6)*density*(1-moments(Q(6))[2]) < Q(4,10**6)
    return total*density**2+Q(1,24*rate**2)+Q(4,10**6)


def plateau_credit(filters, var, k, pair):
    # Keep a pointwise share of the half-step squared difference on
    # plateaux. On gaps charge at most cap for this contribution.
    theta, z, w, n = map(Q, pair)
    assert 0 < theta < 1 and 0 < z < 6 and 1 <= w <= 6 and 1 <= n < 2
    b0,b1,b2,b3,b4 = half_covariances(Q(1), filters)
    assert var == 2*(b0-b2)
    # X uses the jump filter. Consider X(x)-n*X(x +/- 1/2).
    # A,B are the variances of their half sum and half difference.
    D = var-n*(b1-b3)
    B = n*n*(var-2*b2+b0+b4)/2
    A = 2*D+(n*n-1)*var-B
    assert D > 0 and min(A,B) > 0 and var*A >= D**2

    scale = 10**10

    def root(x):
        return Q(isqrt(int(x*scale**2)), scale)

    factor = theta*k*k/(24*n)
    cap = factor*w*w*max(A,B)

    # Enclose the normal density, the upper tail at z, and the expected
    # excess of a standard normal square above w^2.
    lo, hi = Q('.398942279'), Q('.398942281')
    pi0, pi1 = Q('3.14159265'), Q('3.14159266')
    assert 2*pi1*lo**2 < 1 < 2*pi0*hi**2
    a,b,u,v = moments(z)
    upper = Q(1,2)-lo*a
    phi_lo,phi_hi = lo*(1-v),hi*(1-u)
    a,b,u,v = moments(w)
    excess = 2*(w*hi*(1-u)+(1-w*w)*(Q(1,2)-hi*b))
    mean = A+B-4*(root(A*B)+Q(1,scale))/pi0
    # Exact folded-normal moment on the discarded half-line.
    det = var*A-D*D
    assert det > 0
    mass_lo = lo*moments(root(z*z*D*D/det))[0]
    tail_lo = Q(1,2)-hi*moments(root(z*z*var*A/det)+Q(1,scale))[1]
    assert min(mass_lo,tail_lo) > 0
    m = 2*root(D**2/var)*phi_lo*mass_lo+root(2*A/pi1)*tail_lo
    bad = (A+B)*upper + D**2/var*z*phi_hi - 2*root(2*B/pi1)*m
    # No signed deduction for X <= -T*sqrt(var).
    T = n*z/(2-n)
    _,b,_,v = moments(T)
    saved = T*lo*(1-v)+Q(1,2)-hi*b
    credit = factor*(mean-bad-(A+B)*excess-(n-1)**2*var*(1-saved))
    assert credit > 0
    # Integral on [0,1/2] of ((1-x)^3-(1/2-x)^3)^2.
    penalty = Q(3,2)*theta/(1-theta)*Q(153,1280)
    return credit, penalty, cap


def joined(d, target, m, p, k, c, r, y, h, yp, hp, *,
           capped=False, loss=Q(0), threshold=None, extra=None, pair=None, weights=None):
    assert 1 < m < 2 and 0 < p < 1
    assert hp <= 18  # The cross term of the two cubic functions is nonpositive.
    if loss:
        assert not capped and m < threshold-1 < 128
        edge = threshold-1
    t = Q(isqrt(int(10**20*d**3)),10**10)
    assert 0 < y < t and d**3 < c*c

    components = [(Q(1), p), (m, 1-p)]
    if extra:
        j, weight = map(Q, extra)
        assert 2 < j < 128 and 0 < weight < 1-p
        components[1] = (m, 1-p-weight)
        components.append((j, weight))

    average = components
    if weights:
        assert extra and pair
        u, v = map(Q, weights)
        assert 0 < v < 1-u < 1
        average = [(Q(1),u), (m,1-u-v), (j,v)]

    def av(l):
        a = sum(w*kernels(Q(1),l,x)[0] for x,w in average)
        b = sum(w*kernels(Q(1),l,x)[1] for x,w in components)
        return a, b

    U = sum(w*av(x)[0] for x,w in average)
    V = sum(w*av(x)[1] for x,w in components)
    penalty = Q(0)
    if weights:
        credit, penalty, cap = plateau_credit(components, 6*V, k, pair)
        V2 = sum(a*b*kernels(Q(1),x,z0)[1] for x,a in average for z0,b in average)
        V12 = sum(w*av(x)[1] for x,w in average)
        cost = joint_charge(6*V2, 6*V12, 6*V, k, c, r, y, h, yp, hp, Q(pair[1]), cap)
        cost -= credit
    else:
        assert not pair
        cost = common_charge(6*V,k,c,r,y,h,yp,hp,256 if loss else 64)

    @lru_cache(None)
    def polys(s):
        l = 1+s
        a,b = av(l)
        base = 2*a-U+2*k*b-k*k*V+d**3/12-(t-c)**2/6-cost-d*target
        if loss:
            base += d*loss*max(0,s-edge)
        W = l*l*base+l*r*r*s/6
        g = (t-y)*s+(t-c-yp)/2
        j = (t-y)*s*2/3
        D = h*s/2+Q(9,10)+(3+hp)/7+penalty
        E = 4*h*s*s/15+Q(4,3)
        C = h*s/3
        return (4*E*W+l*s*j*j, E*g-s*C*j,
                4*(D*E-s*C*C)*W+l*(E*g*g-2*s*C*g*j+s*D*j*j))

    def verify(coeff, depth=16):
        if min(coeff[0]) > 0 or (min(coeff[1]) >= 0 and min(coeff[2]) > 0):
            return
        assert depth > 0
        left, right = [], []
        for row in coeff:
            a,b = [],[]
            while row:
                a.append(row[0])
                b.append(row[-1])
                row = [(x+y)/2 for x,y in zip(row,row[1:])]
            left.append(a)
            right.append(b[::-1])
        verify(left,depth-1)
        verify(right,depth-1)

    # Each triangular filter at width j changes formula at j-1, j, j+1
    # in l = 1+s. Include all these breakpoints that lie on the test interval.
    end = Q(1) if capped else Q(128)
    nodes = {Q(0), end}
    for j, _ in components:
        nodes.update(s for s in (j-2, j-1, j) if 0 < s < end)
    if loss:
        nodes.add(edge)
    nodes = sorted(nodes)
    for lo,hi in zip(nodes,nodes[1:]):
        verify([bernstein(lambda s: polys(s)[i],lo,Q(hi),8) for i in range(3)])
    if capped:
        print("Joined test at price zero: floor, risk", d,target,flush=True)
        return
    # The linear allowance on long bins raises the final degree by one.
    for i,n in [(1,3),(2,6 if loss else 5)]:
        def tail(z):
            if z == 1:
                # Leading coefficient by the nth forward difference.
                return sum((-1)**(n-j)*comb(n,j)*polys(Q(128+j))[i]
                           for j in range(n+1))/factorial(n)
            return (1-z)**n*polys(128+z/(1-z))[i]
        assert min(bernstein(tail,Q(0),Q(1),n)) > 0
    print("Joined test: floor, risk", d,target,flush=True)


for row in [
    '1.539 .587 1.89414655 0.40732946 0.79405475 2.06725059 1.59362961 0.60788217 1.25757516 0.01804696 0.65761508',
    '1.6 .596 1.8525809 0.4388484 0.81013486 2.16986565 1.63203943 0.66629626 1.35648747 0.02401934 0.64297087',
    '1.7 .613 1.78809638 0.49066104 0.83415465 2.34358622 1.69243695 0.77301242 1.51541344 0.03237487 0.62234677',
    '1.8 .631 1.73174346 0.54356094 0.85817626 2.52316297 1.74819656 0.88791414 1.67845573 0.03893723 0.58421398',
    '1.9 .6509 1.68115637 0.59633461 0.8797289 2.70975007 1.79861232 1.01218902 1.84206474 0.04350547 0.54348165',
    '2 .672 1.63641777 0.64924806 0.90010172 2.90286282 1.844672 1.1472691 2.0015674 0.04583725 0.49421245',
    '2.1 .695 1.59689408 0.7019603 0.91912948 3.10256762 1.88683097 1.2955604 2.14976374 0.04584316 0.438249',
    '2.2 .7198 1.56193098 0.75301481 0.93687698 3.30891322 1.92349167 1.45270697 2.29321632 0.04350888 0.37165878',
]:
    joined(*map(Q,row.split()))

def split_tail(row, bound, upper, price, threshold, deduction, z0, slope, *,
               extra, pair, weights):
    # The scalar test may lose deduction * (length - threshold)_+.
    d, target, *args = map(Q, row.split())
    bound, upper, p, L, penalty, z0, slope = map(
        Q, (bound, upper, price, threshold, deduction, z0, slope))
    assert 0 < d < upper and min(p, penalty, z0, slope) > 0
    joined(d, target, *args, loss=penalty, threshold=L, extra=extra, pair=pair, weights=weights)
    alpha = Q(".12")
    assert (1-alpha)*L/2 > upper/d
    a = (1-alpha)*(d*L)**3/16
    b = p/(1+alpha)
    assert a-b-z0**2 > 0 and (a-b-z0**2)**2 > 4*b*z0**2
    assert 9*a > 4*slope**2*L**2
    density = Q(".399")
    assert 2*Q('3.14159')*density**2 > 1
    phi = density/sum((z0*z0/2)**j/factorial(j) for j in range(41))
    loss = 4*penalty*phi/(alpha*slope*z0*z0)
    assert target-loss > bound
    print("Length cap correction at floor", d, float(loss), "final risk above", bound)


split_tail("1.532 0.58873 1.5236345301 0.4105132207 0.7227811763 2.0515042006 "
           "1.5672439947 0.4787523516 1.6955886925 0 0.9127796324",
           "0.58871","1.6",".25","4.25",".008","3.418","1.373",
           weights=("0.2801730961","0.1610497115"),
           extra=("3.0140430758","0.0835171433"),
           pair=("0.3648471782","0.8229380691","2.9519033411","1.2788898439"))

# At zero price and floor 1.9 all widths are at most two in floor units.
zero_row = ("1.9 .65377 1.3580306725 0.5862293057 0.8340437579 2.7203299654 "
            "1.7832540883 0.7568457370 2.9584685900 0.0223896322 0.7646436498")
joined(*map(Q,zero_row.split()), capped=True,
           weights=("0.4684345211","0.1080625448"),
           extra=("2.5352074502","0.0368580144"),
           pair=("0.6856727517","1.0878962525","3.0822004309","1.2658235063"))

split_tail("1.9 .653655 1.3795743059 0.5861224243 0.8324607633 2.7193924450 "
           "1.7898355483 0.8278815319 2.5815840668 0.0209710735 0.7415388197",
           ".65363","2",".801","3.625",".01","3.39","1.75",
           weights=("0.4705155118","0.0935990695"),
           extra=("2.6666251850","0.0176176582"),
           pair=("0.6786483944","1.0749666126","3.1200329637","1.2700523075"))
