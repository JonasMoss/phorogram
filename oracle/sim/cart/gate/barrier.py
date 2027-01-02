"""Two-sided survival given the actual midpoint. See cart-barrier.md."""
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


if __name__ == "__main__":
    data = [[] for _ in range(B)]
    for i in range(4,B):
        data[i] = allocate(bands(i))
    full, shifted, uniform, fixed = mid.run(data,improve,250)
    assert full >= 917600 and shifted >= 946400
    assert uniform >= 605600 and fixed >= 766200
