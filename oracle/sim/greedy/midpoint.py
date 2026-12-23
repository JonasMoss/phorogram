"""Interval check for the midpoint-only comparison. Requires mpmath."""
from mpmath import iv
iv.dps = 40


def midpoint(root):
    # At a tiny leaf the cost per length lies between the expected root
    # noise and the unsplit cost (all descendants preserve total mass).
    l = iv.mpf(root) / 2**15
    cost = 1/l + iv.mpf([0,1])*l*l/12
    for _ in range(15):
        l *= 2
        t = l*iv.sqrt(l)/4
        d = iv.sqrt(2/iv.pi)*t*iv.exp(-t*t/2)
        # P(|Z|<t) = d * sum_{j>=0} t^(2j)/(2j+1)!!
        term = iv.mpf(1)
        total = term
        for j in range(1,700):
            term *= t*t/(2*j+1)
            total += term
        assert t*t/1401 < iv.mpf('0.5')
        p = d*(total+term*iv.mpf([0,1]))
        cost = (1-p)*(1/l+l*l/12) + p*cost - d/l
    # All subsequent doubling steps combined (see note).
    return cost + iv.mpf([-1,1])/10**30


if __name__ == '__main__':
    a,b = midpoint(16),midpoint(21)
    print(a,b,sep='\n')
    assert a-b > iv.mpf('0.0035')
