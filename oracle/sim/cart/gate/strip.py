"""Integer enclosures of Brownian bridge strip probabilities for cart-signed.md.

The bridge has duration 4, the test runs from time 1 to time 3.
All heights are integers in units 1/M and probabilities in units 1/P.
"""
from functools import cache
from math import factorial

M, P, N = 1024, 10**7, 64
LIMIT = 6*M


def up(x, y):
    return -(-x // y)


def gaussian():
    # exp(-i²/(2(MN)²)) and its multiplier exp(-(2i+1)/(2(MN)²)).
    # Start with the degree-three Taylor lower bound, then round down.
    # At j <= 6MN, j² copies of exp(-1/d) enter the product. Each
    # costs at most (1/(24*d^4) + 3/S), plus the product roundings.
    S = 10**36
    d = 2*(M*N)**2
    last = LIMIT*N
    ratio = S - up(S,d) + S//(2*d*d) - up(S,6*d**3)
    assert last**2 * (up(S,24*d**4) + 5) + last < S//P
    step, value = ratio*ratio//S, S
    out = []
    for _ in range(last+1):
        out.append(value*P//S)
        value, ratio = value*ratio//S, ratio*step//S
    return out


def sine(i):
    # sin(i*pi/N) rounded to within 2/P. Reduce to [0,pi/2].
    i %= 2*N
    if i > N:
        return -sine(i-N)
    i = min(i, N-i)
    a, b = i*3141592653589, N*10**12
    # Alternating series through power 17.
    assert P*2**19 < factorial(19)
    return sum((-1)**j * a**(2*j+1) * b**(16-2*j) *
               (factorial(17)//factorial(2*j+1)) for j in range(9))*P//(b**17*factorial(17))


@cache
def spectrum(width, k):
    # Bracket exp(-(pi*k*M/width)^2) using (1-x/n)^n and (1+x/n)^(-n).
    S, n = 10**20, 2**28
    den = n*(10**12*width)**2
    lo = S - up(S*(3141592653590*k*M)**2, den)
    hi = up(S*den, den+(3141592653589*k*M)**2)
    assert lo >= 0
    for _ in range(28):
        lo, hi = lo*lo//S, up(hi*hi,S)
    return lo*P//S, up(hi*P,S)


PHI = gaussian()
SINE = [sine(i) for i in range(2*N)]
WEIGHT = [1] + [4 if i%2 else 2 for i in range(1,N)] + [1]
BASIS = [[w*SINE[(k*i)%(2*N)] for i,w in enumerate(WEIGHT)]
         for k in range(19)]
# sqrt(8/pi) between the displayed values.
assert 15957691**2*3141592653590 < 8*P**2*10**12 < 15957692**2*3141592653589


@cache
def strip(c, d):
    """Enclose J(c/M,d/M). Outside [-6,6] allow one unit for both tails."""
    if c >= d:
        return 0, 0
    if c < -LIMIT or d > LIMIT:
        lo, hi = strip(max(c,-LIMIT),min(d,LIMIT))
        return lo, min(P,hi+1)
    width = d-c
    m = 3*width//(2*M)
    # Modes k>m cost <= sqrt(2)*exp(-2.25*pi²) < 1/P by Parseval.
    if m == 0:
        return 0, 1
    y = [PHI[abs(c*N+i*width)] for i in range(N+1)]
    low = high = 0
    for k in range(1,m+1):
        sl, sh = spectrum(width,k)
        # Composite Simpson on [0,1]. Derivative bounds for exp(-x²/2)
        # of orders 0,...,4 are 1,1,1,2,3 via Gaussian Fourier moments.
        a, b = 7*width, 22*k*M
        err = 5 + up(P*(3*a**4+8*a**3*b+6*a*a*b*b+4*a*b**3+b**4),
                     180*N**4*(7*M)**4)
        v = abs(sum(u*f for u,f in zip(BASIS[k],y)))//(3*N*P)
        low += sl * max(0,v-err)**2
        high += sh * (v+err)**2
    lo = 15957691 * width * low // (M*P**3)
    hi = up(15957692 * width * high, M*P**3) + 1
    assert 0 <= lo <= hi and lo <= P
    return lo, min(hi,P)


@cache
def mass(w):
    """Lower bound on F(w/M)."""
    return strip(-LIMIT,w)[0]


def check_zero():
    # Reflection at zero gives F(0)=arcsin(1/3)/pi. The endpoints
    # at times 1 and 3 have correlation 1/3. Enclose the arcsine
    # by 18 terms of its series and a geometric tail.
    from fractions import Fraction
    from math import comb

    pi_lo = Fraction(3141592653589,10**12)
    pi_hi = pi_lo + Fraction(1,10**12)
    arc = sum(Fraction(comb(2*k,k),4**k*(2*k+1)*3**(2*k+1)) for k in range(18))
    lo, hi = strip(-LIMIT,0)
    assert lo <= P*arc/pi_hi - 1 and P*(arc+Fraction(1,9**18))/pi_lo <= hi


if __name__ == "__main__":
    check_zero()
    for c,d in [(-6,0),(-1,1),(-2,1),(-3,3),(-6,6)]:
        print(c,d,strip(c*M,d*M))
