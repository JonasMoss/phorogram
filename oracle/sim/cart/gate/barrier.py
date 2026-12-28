"""Two-sided survival given the actual midpoint. See cart-barrier.md."""
from bisect import bisect_left
from math import isqrt
import midpoint as mid
from midpoint import J, Q, S, END, DENSITY, UNIT
from layers import B, allocate, assign, bands
from strip import P, M, PHI, N, mass, up
from wedge import upper_mass


T = 2048             # normal integral grid
D = 128              # relative displacements
LAST = 7*J//4


def survival():
    """Lower probabilities on both sides, for flat and bent barriers."""
    assert M*N % T == Q % J == 0
    area = 0
    flat, bent = [0],[0]
    for i in range(1,6*T+1):
        density = 3989*PHI[i*(M*N//T)]//10000
        area += density
        tail = P//2-area//T
        flat.append((P-2*tail)**2//P)
        # e^(4x²) * upperTail(3x) >= phi(x)*3x/(1+9x²).
        prob = max(0,P-3*tail + density*3*i*T//(T*T+9*i*i))
        assert prob <= P
        bent.append(prob*prob//P)
    return flat,bent


FLAT,BENT = survival()


def flat_values(j):
    # Threshold at the midpoint is z >= r*sqrt(3).
    start = mid.ceilroot(3*(j*Q//J)**2,1)
    return [FLAT[isqrt((max(0,q-start)*T)**2//(2*Q*Q))] for q in range(END)]


BASE = [None]+[flat_values(j) for j in range(1,LAST+1)]


def negative(a,j):
    """Lower integral of success given -Z0=z against the free density.
    a/S is a lower bound for A. Use only intervals q/Q <= z < (q+1)/Q."""
    gains = BASE[j].copy()
    for d in range(1,D//2+1):
        q = j*Q//J+up(Q*a*d*d,2*S*D*D)
        if q >= END:
            break
        h = mid.ceilroot(S*S*(D+d),D-d)
        b = a*d*d//(2*D*D)-up(j*(h-S),J)
        if b <= 0:
            continue
        x = isqrt((T*b)**2*(D-d)//(2*d*S*S))
        gains[q] = max(gains[q],BENT[min(x,6*T)])
    best = total = 0
    for q in range(j*Q//J,END):
        best = max(best,gains[q])
        total += DENSITY[q+1]*best
    return total//(P*Q)


def improve(length,caps):
    a = isqrt(length**3*S*S//16)
    upper = mid.grid.root((length+1)**3,16)
    neg = [negative(a,j) for j in range(1,LAST+1)]
    low = [mass(-j*M//J) for j in range(1,LAST+1)]
    cdf = [mid.cdf(j) for j in range(1,LAST+1)]
    c = [P]*LAST
    if length<96:
        for i in range(LAST):
            r = (i+1)*M//J
            c[i] = upper_mass(r+up(134*(upper-r),1000))

    def coefficient(j,i):
        return max(P*neg[j]//cdf[i],P*low[j]//min(c[i],cdf[i]))

    rates = assign(LAST,coefficient)
    for k in caps:
        total = sum((2*j+1)*rates[j] for j in range(k))
        caps[k] = max(caps[k],UNIT*total//(J*J*P))


# Two tangents and a common cap for a selected midpoint. See cart-barrier.md.
R = 1024                      # normal arguments and scaled tangent parameters
H = 4096                      # sqrt(1+t)
LAST_H = isqrt(3*H*H)
PIN = 128
RAD = 64
STOP = 4*PIN
assert M*N % R == R % PIN == PIN % RAD == 0
assert J == RAD and 128+88 < isqrt(3*128**2)


def normal_tables():
    """One-sided normal integrals and Mills ratios in units 1/P."""
    e = PHI[:6*M*N+1:M*N//R]
    low = [0]
    total = 0
    for value in e[1:]:
        total += value
        low.append(3989*total//(10000*R))
    # Integrate tails directly for relative accuracy. Beyond 4 use
    # v/(1+v^2) <= Mills(v) <= 1/v.
    lower, upper = [], []
    left = right = 0
    for i in range(6*R,-1,-1):
        if i <= 4*R:
            lower.append(P*right//(R*(e[i]+2)))
            upper.append(up(P*(left+2*(6*R-i)+R),R*e[i]))
        if i:
            right += e[i]
            left += e[i-1]
    return low, lower[::-1], upper[::-1]


HALF, MILLS_LO, MILLS_HI = normal_tables()


def mills_ratio(i, high):
    if i <= 4*R:
        return (MILLS_HI if high else MILLS_LO)[i]
    return up(P*R,i) if high else P*i*R//(R*R+i*i)


def bent_mass(x,k,q):
    """Both sides. x = height, k and q are scaled intercept and slope."""
    x = min(x,6*R)
    assert 0 < x <= k and x <= q
    diff = (mills_ratio(2*k-x, True)+mills_ratio(2*q-x, True)
            -mills_ratio(2*(k+q)-x, False))
    assert diff >= 0
    e = PHI[x*(M*N//R)]
    loss = up(399*(e+2)*diff,1000*P)
    return max(0,P//2+HALF[x]-loss)**2//P


def near_mass(x,k):
    x = min(x,6*R)
    assert 0 < x <= k
    loss = up(399*(PHI[x*(M*N//R)]+2)*mills_ratio(2*k-x,True),1000*P)
    return max(0,P//2+HALF[x]-loss)**2//P


def credits_by_pin(length, limit):
    """Lower integral over the negative-midpoint noise layers at each pin.
    a/S is the signal floor. Bin n means -Z0 in [n/PIN,(n+1)/PIN).
    """
    assert RAD <= limit and limit**2*96 <= length**3*RAD**2
    a = isqrt(length**3*S*S//16)
    edge = [a*PIN*(h-H)**2//(S*(h*h+H*H)) for h in range(H,LAST_H+1)]
    out = [0]*STOP
    for j in range(1,limit+1):
        for n in range(j*(PIN//RAD)+1,STOP):
            # At time t=(h/H)^2-1 use a lower common tangent height
            # for the near and far tests.
            idx = bisect_left(edge, n-j*(PIN//RAD))
            h = min(H+idx,LAST_H)
            tt = h*h-H*H
            rt = isqrt(tt)
            # b = z_low - r*h/H - bin_width*(h/H-1)
            b = (n*H-j*(PIN//RAD)*h-(h-H))
            if b <= 0:
                continue
            x = b*R//(PIN*(rt+1))
            if not x:
                continue
            k = x+j*rt*R//(2*RAD*h)
            if idx == len(edge):
                # Use the near tangent alone up to time 2, with t=2
                # for the probability. Its height there is lower by
                # r*(3-(h/H)^2)/(2*h/H).
                end = n*H-j*(PIN//RAD)*h-up(j*(PIN//RAD)*(3*H*H-h*h),2*h)
                x = end*R//(PIN*(isqrt(2*H*H)+1))
                k = x+j*isqrt(2*H*H)*R//(2*RAD*h)
                prob = near_mass(x,k) if x>0 else 0
            else:
                # t^(1/2)*F'(t) = sqrt(t)*((a-z)/(2*sqrt(1+t))-2*a/(2+t)^2).
                slope = ((a*PIN-(n+1)*S)*H*R//(2*h*S*PIN)
                         -up(2*a*R*H**4,S*(h*h+H*H)**2))
                q = max(x,rt*slope//H)
                prob = bent_mass(x,k,q)
            out[n] += (2*j-1)*prob
    return [v//(RAD*RAD) for v in out]


def cap_sides(z, c, top):
    """Upper probability of both sides passing the cap at the given pin.
    top is the upper length bound. No upper bound means use probability one.
    """
    if top is None:
        return P
    # sqrt(1+u) = 1 + j/128. x bounds the intercept divided by
    # sqrt(u), q bounds slope times sqrt(u), both upwards in units 1/R.
    a = 1+isqrt(top**3*S*S//16)
    best = P
    for j in (3,5,8,12,16,24,32,48,64,88):
        h = 128+j
        rt = isqrt((h*h-128**2)*S*S)//128
        x = up((z+c)*S*R, PIN*rt)
        q = up(c*(rt+1)*R,2*PIN*S)+up(a*h*j*j*R,128*rt*(h*h+128**2))
        if x+q >= 6*R or x*q >= 9*R*R:
            continue
        # Phi(x+q)-exp(-2*x*q)*Phi(q-x).
        first = P//2+HALF_UP[x+q]
        second = P//2+(HALF[q-x] if q>=x else -HALF_UP[x-q])
        idx = 1+isqrt(4*x*q*(M*N//R)**2-1)
        best = min(best,first-PHI[idx]*second//P)
    assert 0 <= best <= P
    return up(best**2,P)


def cap_test(top,pay,c):
    """c in 1/PIN. Check all suffixes of the signed surplus integral."""
    total = 0
    for n in range(STOP-1,-c-1,-1):
        if n >= 0 and pay[n]*PIN**2 >= c*c*P:
            prob = P
        else:
            prob = cap_sides(n+1,c,top)
        val = ((pay[n]*PIN**2 if n>=0 else (n+1)**2*prob)-c*c*prob)
        # Common 1/sqrt(2*pi) and bin width omitted.
        i = abs(n if n>=0 else n+1)
        weight = (PHI[(i+1)*(M*N//PIN)] if val >= 0 else PHI[i*(M*N//PIN)]+2)
        total += val*weight
        if total < 0:
            return False
    return True


def upper_normal():
    total = 0
    out = [0]
    for i in range(1,6*R+1):
        total += PHI[(i-1)*(M*N//R)]+2
        out.append(min(P//2,up(399*total,1000*R)))
    return out


HALF_UP = upper_normal()


def best_cap(top,pay):
    """Search for a passing cap. Only the final test is needed for validity."""
    lo,hi = 0,3*PIN//4
    while lo+1 < hi:
        mid = (lo+hi)//2
        if cap_test(top,pay,mid):
            lo = mid
        else:
            hi = mid
    assert cap_test(top,pay,lo)
    return lo*lo*UNIT//(PIN*PIN)


def tangent(length,caps):
    """Check the new estimate alongside the earlier barrier calculation."""
    improve(length,caps)
    values = dict.fromkeys(caps,UNIT)
    cells = [(length,length+1)] if length < 96 else [(96,128),(128,None)]
    for start,end in cells:
        for j in caps:
            pay = credits_by_pin(start,j)
            values[j] = min(values[j],best_cap(end,pay))
    for j in caps:
        caps[j] = max(caps[j],values[j])


if __name__ == "__main__":
    data = [[] for _ in range(B)]
    for i in range(4,B):
        data[i] = allocate(bands(i))
    full, shifted, uniform, fixed = mid.run(data,improve,250)
    assert full >= 917600 and shifted >= 946400
    assert uniform >= 605600 and fixed >= 766200
