"""Couple the CART noise layers under one history. See cart-layers.md."""
from math import isqrt
from strip import M, P, mass, strip, up
from wedge import B, K, N, upper_mass
import midpoint


def assign(count, coefficient):
    """Round a fractional assignment down. Units of weight are 1/P.
    Returns rates for prefix integration, not per-layer probabilities."""
    space = []
    first = 0
    rates = []
    for j in range(count):
        width = 2*j+1
        space.append(width*P)
        available = width*P
        gain = 0
        while available:
            assert first <= j
            rate = coefficient(j,first)
            assert 0<=rate<=P
            take = min(space[first],available*rate//P)
            if not take:
                break
            gain += take
            available -= up(take*P,rate)
            space[first] -= take
            if space[first]:
                break
            first += 1
        rates.append(gain//width)
    return rates


def allocate(rows):
    def coefficient(j,i):
        neg = rows[j][0]
        _, bonus, denom = rows[i]
        return min(P, (neg+bonus)*P//denom)

    return assign(len(rows),coefficient)


def bands(i,count=K):
    """Negative and positive parts of the unconditional success mass."""
    a = isqrt((i+1)**3*M*M//(16*N**3))+1
    small = up(1289*a,1000)
    left = right = 0
    neg = both = pos = 0
    rows = []

    def step(x,y,z):
        if x==y:
            return 0
        return strip(-z,y)[1]-strip(-z,x)[0]

    for j in range(1,count+1):
        r = up(a*j,count)
        # Upper envelope of h*(r+a*(1-h)), 0.866 <= h <= 1.
        if 1000*r <= 732*a:
            w = up(866*(1000*r+134*a),10**6)
        else:
            w = up((a+r)**2,4*a)
        assert right <= w <= a
        z = 2*a+left
        part = step(-r,left,z)
        neg += part
        both += part if z>=small else step(-r,left,small)
        ceiling = a+max(a+w,up(867*a,1000)+up(1000*w,866))
        pos += step(right,w,ceiling)
        left,right = -r,w
        switch = 12*i**3*j*j >= (9*i**3-7*(i+1)**3)*count**2
        if switch:
            low = max(mass(-r),mass(0)-both)-strip(-small,-r)[1]
        else:
            low = max(mass(-r),mass(0)-neg)
        high = mass(w)-upper_mass(0)-pos
        rows.append((max(0,low),max(0,high),upper_mass(w)))
    return rows


def main():
    data = [[] for _ in range(B)]
    for i in range(4,B):
        rows = bands(i)
        data[i] = allocate(rows)
    full, shifted, uniform, fixed = midpoint.run(data)
    assert full >= 904200 and shifted >= 922800
    assert uniform >= 583600 and fixed >= 750900


if __name__ == "__main__":
    main()
