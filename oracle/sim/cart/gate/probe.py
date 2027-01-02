"""Lower masses for an additional parent comparison in the child's search."""
from functools import cache
from math import isqrt
from collar import D, Q, WALLS, up

G = 16                    # ordinate grid for the lower sums
TIMES = (9,10,12,16)      # units of 1/8 in a duration-four bridge
MAX = 2*G


@cache
def normal(diff,den,num,var):
    """Lower density at diff/den for a centered normal of variance num/var."""
    # (1-a/2^30)^2^30 <= exp(-a)
    b = 2*den*den*num*2**30
    s = 10**25
    lo = max(0,s-up(s*diff*diff*var,b))
    for _ in range(30):
        lo = lo*lo//s
    return lo*prefactor(num,var)//s


@cache
def prefactor(num,var):
    return isqrt(var*10**12*Q*Q//(2*num*3141592653590))


@cache
def survive(a,b):
    """Lower 1-exp(-a/b) by the degree-16 binomial inequality."""
    x = 16*b
    return Q-up(Q*x**16,(x+a)**16)


@cache
def grid(s):
    """For fixed z=Y(s/8), bound the two independent conditional masses.
    Each term uses the minimum density and minimum reflection factor on a bin."""
    # y=Y(1) has mean 8*z/s and variance (s-8)/s.
    # w=Y(3) has mean 8*z/(32-s) and variance (24-s)/(32-s).
    def bins(j,dur):
        return [normal(max(abs((k-1)*dur-8*j),abs(k*dur-8*j)),
                       G*dur,dur-8,dur) for k in range(1-4*G,MAX+1)]
    left = [bins(j,s) for j in range(MAX+1)]
    right = [bins(j,32-s) for j in range(MAX+1)]
    middle = [normal(j,G,s*(32-s),256) for j in range(MAX+1)]
    # table[c][j][h] is a lower mass with maximum <= c/G and z>j/G.
    table = []
    for c in range(MAX+1):
        acc = [[0]*len(WALLS)]
        for j in range(c,0,-1):
            r = sum(p*survive(16*(c-k)*(c-j),G*G*(24-s))
                    for k,p in enumerate(right[j],1-4*G) if k<=c)
            start = 1-4*G
            total = moment = 0
            vals = []
            for h,past in zip(WALLS,acc[-1]):
                while start<=c and start*D<=h*G:
                    k = start
                    term = left[j][k+4*G-1]*survive(16*(c-k)*(c-j),G*G*(s-8))
                    total += term
                    moment += k*term
                    start += 1
                l = h*G*total-D*moment
                vals.append(past+middle[j]*l*r//(Q**4*D*G**4))
            acc.append(vals)
        table.append(acc[::-1])
    return table


def adjusted(a,m,w,high):
    """a/m bounds A of the child above. Use the strongest single probe."""
    c = min(MAX,w*G//m)
    out = [upper for _,upper in high]
    for s in TIMES:
        line = grid(s)[c]
        for n,h in enumerate(WALLS):
            # (s/8)*(h/D + a/m * (s-8)/64), raised to at least zero.
            j = max(0,up(s*G*(64*m*h+a*D*(s-8)),512*m*D))
            if j<c:
                out[n] = min(out[n],high[n][1]-line[j][n])
    assert min(out)>0
    return out
