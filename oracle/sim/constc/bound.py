"""Exact arithmetic for constant-c.md §4. Run verify.py to establish the inputs."""
from fractions import Fraction as F
from math import exp, isqrt, sqrt
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

# Round outwards only after checking each threshold. Use decimal strings so
# Arb and Fraction read the same numbers without a binary64 conversion.
CHORD_K = F(53, 32)
HEIGHT = "0.52712"
CUBIC = "0.062293"
CHAIN_CUBIC = "0.06221025"
NOISE = "0.219174"
CHAIN_NOISE = "0.219164"
SAVING = "0.049602"
SCALE = F(13, 8)
LOWER = "0.172709"
SPLIT_UPPER = "0.24499"
UPPER = "0.238192"
GAMMA = "0.58259"
# The fitted-risk premise is separate. check-dilation.py checks it against
# the zero-price row of the homogeneous gap calculation.
FITTED_LOWER = "0.587"
FITTED_RATIO = "2.46"


class Grid(NamedTuple):
    k: str
    cost: str
    error: str
    norm: str
    beta: str
    correction: str


GRID = Grid("0.1943746902", "0.15374695", "0.00684450", "1.596611",
            "0.0280812", "0.032719")

AVERAGED = GRID._replace(error="0.00731566", norm="1.484333", beta="0.0294536",
                         correction="0.034318")

R=10**20
def up(x): return F(isqrt(x.numerator*R*R//x.denominator)+1,R)      # sqrt, rounded up
def expup(x,n=60):                                                    # upper bound for exp(-x), x>0
    t=s=F(1)
    for k in range(1,n): t*=x/k; s+=t
    return 1/s                                                       # exp(x) >= partial sum
CL=F(30004,10**6); CU=F(4295,10**4); gam=F(5825,10**4)               # 0.030004 < C < 0.4295, gamma > 0.5825
N=2*CL/3
def beta(h,M,th):
    e1=expup(2*M*M)/(2*M); e2=expup(M*M)/(2*M)                       # E(K-M)^+ and the root of E((K-M)^+)^2
    tail=2*th*(e1+up(4*CU)*e2/h)
    return (N-up(N/h))/up(F(h))/M-tail/M


def chains():
    # The smoothing bounds already imply the weaker inputs to (4.2).
    assert CL**3 < lower_cube and upper_cube < CU**3 and gam < gamma_lo
    for th, name, target in ((F(1,2), "plain chain", "0.000311"),
                             (F(3,2), "penalized chain", "0.000291")):
        b, h, m = max((beta(F(h), F(m,20), th), h, F(m,20))
                      for h in range(120,320,10) for m in range(36,60))
        assert N*h > F(1,4) and b > F(target)
        print(name, "beta >", float(b), "at h,M =", h, float(m), " c >", float(2*gam*b))


def fl(C,CU=.2262):
    N=2*C/3
    return max(((N-sqrt(N/h))/sqrt(h)-(exp(-2*M*M)/(2*M)+sqrt(4*CU)*exp(-M*M)/(2*M)/h))/M for h in range(5,200) for M in [x/50 for x in range(50,150)])

# Smoothing bounds and Proposition 9. Decimal enclosures for pi and log(2)
# from Machin's identity and the series for 2 atanh(1/3).
def atan_sum(x, terms):
    return sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(terms))

pi_lo = 16*atan_sum(F(1,5),10) - 4*atan_sum(F(1,239),5)
pi_hi = 16*atan_sum(F(1,5),11) - 4*atan_sum(F(1,239),4)
log2_hi = 2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(10)) + F(9,4*3**21)
lam = F(33,40)
r = lam/(2-lam)
series_hi = sum(r**j/(2*j+1) for j in range(20)) + r**20/(41*(1-r))
I_hi = 1/(12*lam)-(1-lam)/(4*lam**2)+(1-lam)**2/(4*lam**2)*2/(2-lam)*series_hi
J_hi = 12*I_hi/lam
K_hi = F(32,7)+F(1,2)-pi_lo**2/12
lower_cube = 27/(4096*K_hi*J_hi)
upper_cube = F(27,1024)*(log2_hi**2+pi_hi**2/12)
assert F('0.11826')**3 < lower_cube
assert upper_cube < F('0.32509')**3

def down(x):
    return up(x)-F(1,R)

n = 1024
s_lo = sum(down(F(1,k)) for k in range(1,n+1))
s_hi = s_lo + F(n,R)
gamma_lo = (2*down(n+F(1,2))-s_hi)/up(2*pi_hi)
gamma_hi = (2*up(F(n))+up(F(1,n))/2-s_lo)/down(2*pi_lo)
assert F(GAMMA) < gamma_lo < gamma_hi < F('0.58260')
factor = 4*gamma_lo/(3*pi_hi)
assert factor*down(lower_cube) > F('0.01005')


def refined_upper(cubic, noise, saving, *, eighths, credits, units,
                  pi, meanLo, meanHi, densityLo):
    """Combine §§3b, 3d and 3e. Node sends the savings as integer credits."""
    # JSON round-trips the binary64 constants used by Node. Check those
    # exact dyadic rationals against the Machin bounds above.
    assert pi_hi < F(pi), "invalid upper bound on pi"
    assert 0 < F(meanLo) < 8/pi_hi < 8/pi_lo < F(meanHi), "invalid bounds on 8/pi"
    assert F(densityLo) > 0 and 2*pi_hi*F(densityLo)**2 < 1, "invalid normal density bound"
    if type(eighths) is not int or F(eighths, 8) != SCALE:
        raise ValueError("children.js and split.py must use the same h")
    if type(units) is not int or units != 10**12:
        raise ValueError("invalid credit units from children.js")
    if type(credits) is not int or not 0 < credits < 8*units:
        raise ValueError("invalid integer saving from children.js")
    # The rounded savings printed in the note must themselves suffice.
    extra = F("0.00477691")
    assert F(credits, units) > extra, "insufficient second split saving"
    cost = F(cubic)*SCALE**2 + F(noise)/SCALE - F(saving) - extra
    assert 0 < cost < F(SPLIT_UPPER), "combined split cost exceeds the claimed upper bound"
    return SPLIT_UPPER


def tracking_upper(upper, gain, units):
    """Proposition 12, using only the rounded tracking and tail estimates."""
    assert type(gain) is int and units == 10**6
    tracking = F("0.8678")
    assert F(gain, 2*units) > tracking, "insufficient two-step gain"
    # For L > 40 the dyadic length estimate has ratio below 1/2.
    long_second = 2 * 80**2 * 8 * expup(F(40**3, 1024), 120)
    assert long_second < F(1, 10**18)
    tail = F("0.000121")
    assert 1066*expup(F(16)) + up(long_second) < tail
    gap = down(tracking/3)-up(F(upper))
    deficit = F("0.000392")
    assert gap > 0 and gap**2 > 6*deficit+tail, "insufficient kink deficit"
    assert 2*gamma_hi < F("1.1652")
    assert F("1.1652")*(1-deficit) < F("1.16475")
    print(f"Two-step gain {gain}/{units}, D > 0.8678, beta < 0.999608, c < 1.16475")


def consequences(chord_k, lower, upper, grid):
    print("Smoothing bounds: 0.11826 < C < 0.32509")
    print("Proposition 9: c >", float(factor*down(lower_cube)))

    chord_cube = 27/(8192*chord_k)
    assert F('0.125781')**3 < chord_cube
    assert factor*down(chord_cube) > F('0.01103')
    print("With the chord certificate: C > 0.125781 and c > 0.01103")

    lo, hi = F(lower), F(upper)
    assert 0 < lo < hi and factor*down(lo**3) > F("0.01774")
    # Corollary to Proposition 11, using only the rounded bounds in the note.
    k, cost, error, norm, beta_lo, correction = map(F, grid)
    numerator = k-(cost+hi/3)/2-up(2*hi*error/3)
    assert numerator/norm > beta_lo, "rounded grid bounds do not establish beta"
    assert 2*F(GAMMA)*beta_lo > correction, "gamma and beta do not establish c"
    assert 16*F("6.45")**2*hi**3 < 9 < 16*F("10.45")**2*lo**3, "sample-size factor"
    assert F(FITTED_RATIO)*hi < F(FITTED_LOWER)
    print("Proposition 9 with the two-time comparison: c >", float(factor*down(lo**3)))
    print(f"{lower} < C < {upper}, c > {grid.correction}")
    print("Sample-size factor between 6.45 and 10.45")
    print(f"Given the separate result K_* > {FITTED_LOWER}, "
          f"the fitted risk ratio exceeds {FITTED_RATIO}")


if __name__ == "__main__":
    chains()
    assert factor*down(F('0.2075')**3) > F('0.0233')
    b = fl(.2075)
    print("with 0.2075 <= C <= 0.2262 (95% interval, not a proof): beta >",b," c >",2*.5825*b)
    print("Arithmetic only. The following assumes the inputs checked by verify.py.")
    consequences(CHORD_K, LOWER, UPPER, AVERAGED)
