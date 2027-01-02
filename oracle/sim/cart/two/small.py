"""Upper sum for the exceptional event. Only integer arithmetic."""

S = 10**15
N = 256

def ceildiv(a, b):
    return -(-a // b)

def exponential(x, upper):
    # x is in units 1/S. Use (1+x/2^26)^(-2^26) or (1-x/2^26)^(2^26).
    d = S << 26
    assert 0 <= x < d
    y = ceildiv(d*S, d+x) if upper else S-ceildiv(x, 1 << 26)
    for _ in range(26):
        y = ceildiv(y*y, S) if upper else y*y//S
    return y

h = 5*S//N
assert N*h == 5*S
total = 0
for b in range(0, 5*S, h):
    inner = 0
    for a in range(0, 5*S, h):
        u = a + 866*S//1000
        v = max(0, abs(b + 366*S//1000 - a) - h)
        weight = exponential((u*u+v*v)//(2*S), True)
        hit = exponential(ceildiv(2*(a+h)*(b+h), S), False)
        inner += weight*(S-hit)
    total += inner**2
# 2 / phi(0), two half-integrals each with two normalizing constants.
upper = ceildiv(2*1000*399**4*h**3*total*S, 398*1000**4*S**7)
# Three Gaussian tails. Each is bounded by exp(-12.5).
upper += 3*exponential(25*S//2, True)
print('P(M < 1/2) <=', upper, '/', S)
assert 1000*upper < 8*S
