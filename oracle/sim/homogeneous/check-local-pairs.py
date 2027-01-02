"""Outward Brownian maxima and last passages for paired points at d=1.9.

Run with assertions enabled. See 'Pairing points one bin apart' in knot-noise.md.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

d = F(19, 10)
A = d**3 / 12
S = 10**12
N = 600
M = 4*N


def ceildiv(a, b):
    return -((-a)//b)


def root(x, upper=False):
    n = isqrt(x.numerator*S*S//x.denominator)
    return F(n+upper, S)


def layer(i, upper):
    x = F(i, N)
    return x*x if x*x <= A else 2*root(A, upper)*x-A


def horizon(v, k, base=2):
    """Upper bound on the mean horizon and lower bound on its support.

    k bounds max f from below, where f^2=(base+e)(2v-Ae).
    Output in units 1/S.
    """
    limit = min(F(2), root(1+2*v/A, True))
    best = limit
    start = min(F(2), root(1+2*v/A))
    k2 = 2*base*v+max(0, v-A*base/2)**2/A
    for h in range(69, 98, 4):
        t = 1+F(h, 100)*(limit-1)
        z = t*t-1
        num = t*(A*(base+2*z)-2*v)
        if num <= 0 or A*z >= 2*v:
            continue
        f2 = (base+z)*(2*v-A*z)
        b = t+(f2-k*root(f2))/num
        assert b >= 1
        candidate = b+f2/(2*num*num)
        if candidate < best:
            best = candidate
            start = max(F(1), t+(f2-root(k2*f2, True))/num)
    assert 1 <= start <= best <= 2
    return ceildiv(best.numerator*S, best.denominator), int(start*S)


def phi_table():
    # Enclose exp(-y) between powers of (1-y/n) and 1/(1+y/n).
    a, b = 398942280401, 398942280402
    assert 2*F("3.141592653590")*a*a < S*S < 2*F("3.141592653589")*b*b
    lo, hi = [], []
    unit = S*S
    den = M*M*2**43
    for j in range(8*M+1):
        v = unit-ceildiv(unit*j*j, den)
        w = ceildiv(unit*den, den+j*j)
        assert 0 < v <= w
        for _ in range(42):
            v = v*v//unit
            w = ceildiv(w*w, unit)
        lo.append(a*v//unit)
        hi.append(ceildiv(b*min(w, unit), unit))
    return lo, hi


def primitive(phi, upper):
    # Integral from zero. Trapezoid error <= x/(24 M^2) since |phi''| <= 1/2.
    total = [0]
    running = 0
    for i in range(1, len(phi)):
        running += phi[i]+phi[i-1]
        if upper:
            total.append(ceildiv(running*12*M*M+i*S, 24*M*M*M))
        else:
            total.append((running*12*M*M-i*S)//(24*M*M*M))
    return total


def moments(i, lo, hi, cdf, tail):
    # Lower bounds on I_j(z) on [(i-1)/N,i/N], using I_j(z)/z decreasing.
    k = 4*i
    a, b = 2*tail[k], S-2*cdf[k]
    vals = [a]
    for j in range(1, 6):
        den = N*N*(2*j-1)
        a, b = max(0, (2*i*N*lo[k]-i*i*b)//den), ceildiv(2*i*N*hi[k]-i*i*a, den)
        assert a <= b
        vals.append(a*(i-1)//i)
    return vals


def separated_sum(times, weights, limit):
    """Sum w_i w_j over times[i]+times[j]>limit, in linear time."""
    total = suffix = 0
    j = len(times)
    for t, w in zip(times, weights):
        while j and t+times[j-1] > limit:
            j -= 1
            suffix += weights[j]
        total += w*suffix
    return total


def late(K, H, L, B, v, base, lo, hi, mills):
    """First visits requiring an excessively wide span. Times use units 1/S.

    K,H are upper threshold and available h cutoff in units 1/M.
    Use x=i^2/(i^2+(n-i)^2) for the fraction of the random horizon.
    """
    n = 480 if base < 2 else 128
    step = M//(600 if base < 2 else 120)
    e = v/A-F(base, 2)
    if e >= F(5, 2) or H < step:
        return 0
    # Parameters at the upper v endpoint; the actual k there is at most k_hi.
    k_hi = root(2*base*v+max(0, e)**2*A, True)
    times, panels = [], []
    for i in range(n-1):  # omit the last interval at x=1
        x, y = i*i, (i+1)**2
        p, q = x+(n-i)**2, y+(n-i-1)**2
        times.append(min(S, x*B//p))
        # Lower bound for arcsine mass divided by (1+2L*x_right).
        den = q*S+2*L*y
        weight = 2*n*113*q*S*S//(355*max(p, q)*den)
        beta = isqrt(L*y*S*S//den)+1
        slope = isqrt(q*S**3//(B*(q-y)))+1
        panels.append((weight, beta, slope))
    assert times == sorted(times)
    total = 0
    for j in range(step, min(M//2, H)+1, step):
        h = F(j, M)
        # Solve g_v(e')=h on the increasing branch.
        upper = e+root(min(e, 0)**2+(2*k_hi-h)*h/A, True)
        limit = int((2*root(1+upper/2, True)-1)*S)
        if limit >= 2*S:
            break
        weights = []
        for mass, beta, slope in panels:
            p = ceildiv((K+j)*beta, S)
            q = ceildiv(j*slope, S)
            weights.append(0 if q > 8*M else mass*mills[p]*lo[q]//(S*hi[0]))
        amount = separated_sum(times, weights, limit)
        if j == step and (K == M or base < 2):
            assert amount == sum(x*y for t, x in zip(times, weights)
                                 for u, y in zip(times, weights) if t+u > limit)
        total += lo[K+j]*amount
    return 2*step*total//(M*S*S)


def scan(lo, hi, cdf, cdf_hi):
    """32 levels of the least rolling two-bin increment, fixed and scanned."""
    def maximum(i):
        # F(t) = Phi(t)^2 - phi(t)^2 - t phi(t) Phi(t), t=i/M.
        if i < -8*M:
            return 0, 1
        if i < 0:
            a, b = max(0, S//2-cdf_hi[-i]), S//2-cdf[-i]
        else:
            a, b = S//2+cdf[i], min(S, S//2+cdf_hi[i])
        p, q = lo[abs(i)], hi[abs(i)]
        u, v = (q*b, p*a) if i >= 0 else (p*a, q*b)
        left = max(0, ((a*a-q*q)*M-i*u)//(M*S))
        right = min(S, ceildiv((b*b-p*p)*M-i*v, M*S))
        assert 0 <= left <= right <= S
        return left, right

    # For |t| >= 8, phi(t) and the smaller normal tail are at most 1/S.
    assert hi[-1] <= 1
    dist = {i: maximum(i) for i in range(-12*M, 8*M+1)}
    f_lo = f_hi = s_lo = s_hi = 0
    for j in range(1, 33):
        # The scan is decreasing in the level, even though its integrand
        # can have either sign. Evaluate at two separate rounded levels.
        u = isqrt(j*M*M//2)
        v = u+(2*u*u < j*M*M)
        for i in range(-8*M, 8*M):
            a, b = min(abs(i), abs(i+1)), max(abs(i), abs(i+1))
            high = hi[a]*dist[i+1-u][1]
            low = lo[b]*dist[i-v][0]
            f_hi += 2*high
            f_lo += 2*low
            # Maximum at an endpoint, lower minimum allowing an interior vertex.
            top = max(i*(2*i-u), (i+1)*(2*(i+1)-u))
            bottom = min(i*(2*i-v), (i+1)*(2*(i+1)-v))
            if 4*i <= v <= 4*(i+1):
                bottom = (-v*v)//8
            s_hi += top*(high if top >= 0 else lo[b]*dist[i-u][0])
            s_lo += bottom*(low if bottom >= 0 else hi[a]*dist[i+1-v][1])
    # The omitted tails are positive. Both together cost <= 41 phi(8) per level.
    tail = 32*41
    fixed = f_lo//(M*S), ceildiv(f_hi, M*S)+tail
    best = s_lo//(M**3*S), ceildiv(s_hi, M**3*S)+tail
    assert 5519*S//10000 < fixed[0] <= fixed[1] < 5531*S//10000
    assert 13059*S//10000 < best[0] <= best[1] < 13093*S//10000
    print("32 levels, fixed and scanned in trillionths", fixed, best)


def check():
    lo, hi = phi_table()
    cdf = primitive(lo, False)
    cdf_hi = primitive(hi, True)
    scan(lo, hi, cdf, cdf_hi)
    tail = [max(0, S//2-v) for v in cdf_hi]
    assert tail[-1] == 0
    table = [moments(k, lo, hi, cdf, tail) for k in range(1, 3*N+1)]
    weights = [cdf[j]*lo[j+1] for j in range(3*M)]

    # Lower bound for 1-x*Q(x)/phi(x) at x=j/M.
    mills = [max(0, S-ceildiv(j*(S//2-cdf[j])*S, M*lo[j])) for j in range(5*M+1)]

    def events(K, H, level, k_lo, base=2):
        L, B = horizon(level, k_lo, base)
        # Threshold and h cutoff in units 1/M, time horizon in units 1/S.
        assert 0 <= H < K <= 4*M and S <= B <= L <= 2*S
        slope = isqrt(2*L*S)+1
        # First event. Truncate the y integral at 3 and the tail at 8.
        p = 16*sum(w*tail[min(8*M, K+ceildiv(slope*j, S))]
                   for j, w in enumerate(weights, 1))//(M*S*S)
        q = 0
        for k, vals in enumerate(table, 1):
            # u/M = threshold+z_right, v/M subtracts 3 times the h cutoff.
            u = K+4*k
            v = u-min(3*H, 6*(k-1))
            a = 12*(k-1)-2*u
            mass = cdf[u]-cdf_hi[v] if a >= 0 else cdf_hi[u]-cdf[v]
            h = max(0, (a*mass+2*M*(lo[v]-hi[u]))//(9*M))
            y = 0
            for f in reversed(vals):
                y = f+y*S//(2*L)
            q += h*(y*S//L)
        q = q*4*113//(355*N*S)
        r = late(K, H, L, B, level, base, lo, hi, mills)
        assert 0 <= p+q+r <= S
        return p, q, r

    # Pair at -1/2, 1/2. Test the first eight levels of the central cost.
    centered = []
    for j in range(1, 9):
        w = F(j, 8)
        # Central overlap at least 1 on one bin, 1/2 on the other.
        k2 = 6*w+max(0, 2*w-3*A/4)**2/A
        single2 = max(2*w+max(0, w-A)**2/(3*A), (2*w/3+A/2)**2/A)
        # Round both the two-bin and single-bin thresholds up.
        K = isqrt(int(k2*M*M))+1
        H = K-isqrt(int(single2*M*M))-1
        p, q, r = events(K, H, 2*w, root(k2), F(3, 2))
        centered.append(p+q+r)
    down = [x*10**6//S for x in centered]
    assert down == [60164, 27120, 12504, 5507, 2248, 921, 352, 125]
    assert centered[-1]*10**6 > 125*S
    assert sum(down) > 108940 and ((A+1)/d)**3 > F(27, 48)
    print("First eight central probabilities in millionths, down", down)

    main = added = extra = 0
    for i in range(1, 2*N+1):
        p, q, r = events(8*i, 4*(i-1), layer(i, True), F(2*i, N))
        dv = int(layer(i, False)*S)-int(layer(i-1, True)*S)-1
        assert dv > 0
        main += dv*p
        added += dv*q
        extra += dv*r
    bound = (A+F(main+added, S*S))/d
    assert (A+F(main, S*S))/d > F(31455, 10**5)
    assert bound > F(320471, 10**6)
    print("First event alone, millionths, down", (A+F(main, S*S))/d*10**6//1)
    print("With last passages, millionths, down", bound*10**6//1)
    final = bound+F(extra, S*S)/d
    assert final > F(321047, 10**6)
    print("With first passages, millionths, down", final*10**6//1)


if __name__ == "__main__":
    check()
