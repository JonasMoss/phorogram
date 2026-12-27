"""Try the decreasing two-extrema payment in the full-pruning ranges table."""
from functools import partial
from math import isqrt

import ranges as r
import shape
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


def main(paired=None):
    if not __debug__:
        raise RuntimeError('enable assertions')
    checks()
    data = [[] for _ in range(r.END)]
    for i in range(4,r.END):
        data[i] = r.extend(i,r.bands(i,r.K) if i<r.B else r.overlap(i))
    large = r.mid.credits(r.improve)
    method = partial(r.price,both=True,q=16)
    estimate = tighten if paired is None else paired(data)
    result = r.full_bound(data,large,method,973800,tighten=estimate)
    assert result >= 1059000


if __name__=='__main__':
    main()
