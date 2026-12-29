"""Integer lower bound on the spare length forced by three bins against two."""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')

S = 10**6
T = 2618970
assert 1000*(T-1)**2 < 6859*S*S < 1000*T*T
assert 1000*205**2*100**3 <= 6859*100**2*85**3
assert 55132**2*355**2 < 3*(113*100000)**2
assert 2*10**12 < 3141592*798**2
assert 2*10**9 < 3141592*637


def exp_lower(n, d):
    # Return a lower bound on S*exp(-n/d).
    scale = 10**16
    assert 0 <= n < (d << 32)
    p = scale-(scale*n+(d << 32)-1)//(d << 32)
    for _ in range(32):
        p = p*p//scale
    return p*S//scale


def bridge(j0):
    # Lower bounds from lines of slope -j/1000, tested out to v=6.
    values = []
    for i in range(1,6001):
        # v=i/1000, Mills ratio >= R=N/D.
        N = 1000*i*(i*i+5*S)
        D = i**4+6*S*i*i+3*S*S
        # beta=min(2.05,3*(v*v-(j0/1000)^2)_+*R), rounded down at 1/10000.
        vv = max(0,i*i-j0*j0)
        b = min(20500, 3*vv*N*10000//(S*D))
        assert b*N <= 20000*D
        n = 12*vv*10000**2*D - 6*b*10000*vv*N + b*b*S*D
        values.append(exp_lower(n,24*S*10000**2*D))
    lines = [(min(6000*j,min(y+j*i for i,y in enumerate(values))),j)
             for j in range(1,700,10)]
    table = [max(0,max(a-j*i for a,j in lines)) for i in range(6001)]
    assert table[-1] == 0
    return table


cost = [bridge(j*100) for j in range(26)]


def root_upper(n):
    return isqrt(n)+1


def mass(h, step):
    g = S-h
    G = isqrt(g*S)
    M = (798*root_upper(h*S)+999)//1000
    sd = root_upper(S**3//(3*g))
    linear = 2*M + 798*h*sd//(1000*S) + T*h*h//(4*S*S)+2
    rr = 2*root_upper(1637*h*S//1000) + T*h//(2*S)+1
    # a and |w| on a rectangular grid.
    pa = [exp_lower(g*(1+abs(T-a)+step//2)**2,S**3)
          for a in range(step//2,6*S,step)]
    pw = [exp_lower(3*g*(w+step//2)**2,4*S**3)
          for w in range(step//2,3*S,step)]
    total = 0
    delta = 3*step//4+2

    def residual(x):
        return (rr + 2*h*root_upper(sd**2+(abs(x)+delta)**2)//S + 1)**2

    def subtract(z, j):
        return max(0,abs(z-j)-delta)**2

    for a, p in zip(range(step//2,6*S,step),pa):
        for w, q in zip(range(step//2,3*S,step),pw):
            z, z3 = -a-w//2, a-w//2
            wmax = w+step//2
            penalty = S*S//100+residual(z+T)+residual(w)+residual(z3-T)
            A, B = T//2, T+T//2
            # Upper bound deterministic strip losses, in units S^2.
            left = (subtract(z,-B),subtract(z,-A),subtract(w,-A))
            right = (subtract(w,A),subtract(z3,A),subtract(z3,B))
            best = 6000
            for num in (8,9,10):
                r = max(S//2,num*a//10)
                diff = abs(r-a)+step//2
                gap = r*r+2*diff**2+3*wmax**2//2
                small, large = (abs(r-A)+2)**2, (abs(r-B)+2)**2
                strip = (max(0,large-left[0])+max(0,large-right[2])+
                         sum(max(0,small-x) for x in (left[1],left[2],right[0],right[1])))
                weights = 2*max(2*diff,wmax)+2*max(r,wmax)
                value = (g*gap+h*strip)//S+1+penalty+linear*weights
                best = min(best,1+1000*value//(2*r*G))
            total += cost[min(25,G*(w-step//2)*10//(S*S))][best]*p*q
    return total*step*step*55132*g//(100000*S**5)


total = sum(mass(h*S//400, S//20) for h in range(1,61))
assert total == 8126706
assert total*10000 > 203*400*S
print("Mean forced displacement at least", total, "/", 400*S)


# Nearly maximal count. Enclose the three truncated moments for 2M > x.
def moments(x):
    def t(n, integrate=False):
        return sum(Q(-x*x, 2)**k/(factorial(k)*(1+2*k*integrate)) for k in range(n+1))

    lower, upper = Q("1.25331413"), Q("1.25331415")
    assert lower**2 < Q("3.14159265")/2 < Q("3.14159266")/2 < upper**2
    p, q = t(15), t(16)
    h, j = lower-x*t(16, True), upper-x*t(15, True)
    return [(p, q), ((x*p+h)/2, (x*q+j)/2),
            (((x*x+2)*p-x**3*j)/12, ((x*x+2)*q-x**3*h)/12)]


one, two = moments(1), moments(2)
middle = [(p-y, q-x) for (p, q), (x, y) in zip(one, two)]
for row, lo, target in [(middle, (47119, 33826, 8884), 1228), (two, (13533, 16384, 2965), 1066)]:
    for (a, b), k in zip(row, lo):
        assert Q(k, 100000) <= a <= b <= Q(k+2, 100000)
    p, m, c = (Q(i, 100000) for i in lo)
    h = Q(2, 100000)
    result = (3*(Q("2.61896")*(p+c/2)+m)**2/(2*p+c+3*h)
              + Q(8, 9)*(p-c-h) - Q("15.718")*(p+h))
    assert result > Q(target, 1000)
assert Q("2.294")/Q("5.7") > Q(".402")
print("Score gain per original unit of length at nearly maximal counts exceeds 0.402")
