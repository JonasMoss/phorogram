"""Full-pruning CART with the two-extrema payment and optional midpoint tangents."""
from argparse import ArgumentParser
from functools import partial
from math import isqrt

import ranges as r
import shape
from barrier import tangent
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


def main(paired=None, *, tangents=False):
    if not __debug__:
        raise RuntimeError('enable assertions')
    checks()
    data = [[] for _ in range(r.END)]
    for i in range(4,r.END):
        data[i] = r.extend(i,r.bands(i,r.K) if i<r.B else r.overlap(i))
    large = r.mid.credits(tangent if tangents else r.improve)
    if tangents:
        for length in (7,12,16,24,33,48,64,96):
            print("length",length,"local credit in millionths",
                  large[length][0][0]*10**6//r.UNIT,flush=True)
    method = partial(r.price,both=True,q=16)
    estimate = tighten if paired is None else paired(data)
    minimum,offset = (973821,325) if tangents else (973800,259)
    result = r.full_bound(data,large,method,minimum,tighten=estimate,offset=offset)
    if tangents:
        assert result >= 1092922
        assert 36342**3 < 48*10000**3
        assert 36342*result > 36300*1094180
    else:
        assert result >= 1059000


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tangents",action="store_true",
                        help="include the conditional midpoint test for lengths from seven")
    main(tangents=parser.parse_args().tangents)
