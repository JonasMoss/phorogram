"""Integer certificates for the Gaussian transition price. Python 3.9+."""
from math import factorial, isqrt, lcm
from fractions import Fraction

scale, cap = 20, 1600   # units of 1/20
unit = 1 << 48
size = 19  # bytes per coefficient, enough even for unit ** 3

def atan_partial(d, last):
    return sum(Fraction((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(last+1))

# Machin's formula with alternating lower and upper partial sums.
pi_lo = 16*atan_partial(5,45)-4*atan_partial(239,14)
order = 180  # even, hence an upper polynomial for exp(-x) on x >= 0
den = (2*scale)**order * factorial(order) * lcm(*range(1,2*order+2,2))
coef = [(-1)**i*(den//((2*scale)**i * factorial(i)*(2*i+1)))
        for i in range(order+1)]

def survival(j):
    # CDF(j/scale) <= sqrt(2*j/(pi_lo*scale)) * poly(j)/den.
    poly = 0
    for c in reversed(coef):
        poly = poly*j+c
    assert poly >= 0
    square = (unit*poly)**2 * 2*j*pi_lo.denominator//(den**2*scale*pi_lo.numerator)
    return max(0,unit-1-isqrt(square))

def pack(mass):
    return int.from_bytes(b''.join(x.to_bytes(size,'little') for x in mass),'little')

def exponential(x, last):
    # Taylor polynomial for exp(-x). Odd gives a lower bound, even an upper.
    return sum((-x)**i/factorial(i) for i in range(last+1))

def ceiling(x):
    return -(-x.numerator//x.denominator)

def iterate(price, upper):
    if upper:
        # theta = 1/3, m = sqrt(3) exp(-t/3)
        m = ceiling((isqrt(3*unit**2)+1)*exponential(Fraction(price,3*scale),32))
        weights = [ceiling(unit*(1-exponential(Fraction(price-j,3*scale),31)))
                   for j in range(price)]
        moment = unit
    tail = [unit]+[survival(j) for j in range(1,cap+1)]+[0]
    noise = [x-y for x,y in zip(tail,tail[1:])]
    assert min(noise)>=0 and sum(noise)==unit
    z = pack(noise)
    g = [unit]+[0]*cap
    for depth in range(1,501):
        raw = (pack(g)**2*z).to_bytes((3*cap+1)*size,'little')
        if upper:
            correction = sum(x*int.from_bytes(raw[j*size:(j+1)*size],'little')
                             for j,x in enumerate(weights))
            c = (correction+unit**3-1)//unit**3
            if 4*m*c <= unit**2 and 2*m*moment <= unit**2:
                print('upper price',Fraction(price,scale),'at depth',depth-1,
                      'm,c,moment in 2^-48 units:',m,c,moment)
                return
            moment = c+(m*moment**2+unit**2-1)//unit**2
        g = [0]*(cap+1)
        for j in range(price+1,3*cap+1):
            g[min(j-price,cap)] += int.from_bytes(raw[j*size:(j+1)*size],'little')
        g = [x//(unit**2) for x in g]
        g[0] = unit-sum(g)
        assert min(g)>=0
        mean = sum(j*x for j,x in enumerate(g))
        if not upper and mean > (price-scale)*unit:
            print('depth',depth,'mean lower bound',Fraction(mean,scale*unit),
                  '> price minus one',Fraction(price-scale,scale))
            return
    raise RuntimeError('no certificate')
if __name__=='__main__':
    iterate(89,True)
    iterate(85,False)
