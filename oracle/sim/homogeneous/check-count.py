"""Fifth derivative count certificate in bin-response.md §5."""
from fractions import Fraction as Q
from math import comb, factorial, lcm

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')

t0, t1, t2, c0, c1, c2, penalty, mu, risk = map(Q, (
    '.379', '.424', '.131', '.6106', '-.0812', '.01318', '2.943', '.3647', '.8255'))
increments = [(Q(a), Q(m)) for a, m in (
    ('.318','.216'), ('.249','.334'), ('.181','.466'), ('.728','.693'))]
pi_lo, pi_hi = Q('3.14159'), Q('3.14160')


def spectral():
    # Coefficients of the integral lower bound on twice the trace.
    degree = 86
    T = [Q(0)]*(degree+1)
    cost = variance = Q(0)
    for i in range(128):
        left, right = Q(i,64), Q(i+1,64)
        x = (left+right)/2
        y = (Q('3.1')*x)**2
        a = 2*sum((-y)**j/factorial(2*j+2) for j in range(12))
        a = max(0, a/(1+t0*x**2+t1*x**6+t2*x**10))
        a = Q(a*10**12//1,10**12)
        assert 0 <= a <= 1
        moments = [(right**(k+1)-left**(k+1))/(k+1) for k in range(0,degree+1,2)]
        cost += a*a*(moments[0]+t0*moments[1]+t1*moments[3]+t2*moments[5])/pi_lo
        variance += a*a*moments[1]/pi_lo
        for j,m in enumerate(moments):
            T[2*j] += 4*(-1)**j*a*m/(pi_hi*factorial(2*j+2))
    return cost, variance, T


def excess(sd, m):
    # Upper bound E((sd*Z)^2-m^2)_+ using Taylor polynomials for phi and Phi.
    z = m/sd
    assert 1 < z < 5
    rho = Q('.398943')
    assert 2*pi_lo*rho**2 > 1
    e = area = Q(0)
    for i in range(62, -1, -1):
        e = 1-e*z*z/(2*i+2)
        area = Q(1,2*i+1)-area*z*z/(2*i+2)
    # 1-z^2 is negative, so use a lower bound on the upper tail.
    val = 2*sd*sd*(z*rho*e + (1-z*z)*(Q(1,2)-rho*z*area))
    return Q(-(-val*10**12//1),10**12)


def add(*vectors):
    out = [Q(0)]*max(map(len,vectors))
    for v in vectors:
        for j,x in enumerate(v):
            out[j] += x
    return out


def mul(*vectors):
    out = [Q(1)]
    for v in vectors:
        work = [Q(0)]*(len(v)+len(out)-1)
        for j,x in enumerate(out):
            if x:
                for k,y in enumerate(v):
                    if y:
                        work[j+k] += x*y
        out = work
    return out


def poly(t, cost, trace):
    # tridiagonal [[a,-u,0],[-u,b,-v],[0,-v,c]], linear term (x,y,z).
    def term(n,k):
        return [Q(0)]*n+[k]
    u = term(4,1/(720*t))
    v = term(8,1/(1209600*t1))
    a = add(term(2,Q(1,12)),term(4,1/(120*t)))
    b = add(u,v,term(8,1/(720**2*t1)))
    c = add(v,term(12,(Q(1,30240**2)+Q(691,1307674368000))/t2))
    bc = add(mul(b,c),mul([-1],v,v))
    ab = add(mul(a,b),mul([-1],u,u))
    det = add(mul(a,bc),mul([-1],u,u,c))
    x = term(2,(1+c0/t)/12)
    y = term(4,-c1/(720*t1))
    z = term(6,c2/(30240*t2))
    num = add(mul(x,x,bc),mul(y,y,a,c),mul(z,z,ab),
              mul([2],x,y,u,c),mul([2],y,z,v,a),mul([2],x,z,u,v))
    offset = cost + risk + penalty*mu + c0*c0/t + c1*c1/t1 + c2*c2/t2
    out = add(mul(det,add([penalty,-offset],[0]+trace)),[0]+num)
    assert not any(out[:14]) and out[14] > 0
    return out[14:]


def certify(poly, left, right):
    # Transform to [0,1], convert to Bernstein form. All common scales positive.
    base = lcm(left.denominator,right.denominator)
    a,h = int(left*base), int((right-left)*base)
    common = lcm(*(v.denominator for v in poly))
    n = len(poly)-1
    p = [int(v*common)*base**(n-i) for i,v in enumerate(poly)]
    q = [h**i*sum(p[j]*comb(j,i)*a**(j-i) for j in range(i,n+1)) for i in range(n+1)]
    common = lcm(*(comb(n,i) for i in range(n+1)))

    def split(row,depth):
        if min(row)>0:
            return
        assert depth > 0 and min(row[0],row[-1])>0, (left,right,depth)
        lo,hi = [],[]
        while row:
            lo.append(row[0]<<(len(row)-1))
            hi.append(row[-1]<<(len(row)-1))
            row = [x+y for x,y in zip(row,row[1:])]
        split(lo,depth-1)
        split(hi[::-1],depth-1)
    q = [q[i]*(common//comb(n,i)) for i in range(n+1)]
    split([sum(q[i]*comb(j,i) for i in range(j+1)) for j in range(n+1)],20)


cost, variance, trace = spectral()
sd = Q('.1721')
assert variance < sd*sd
cost += sum(a*excess(sd,m) for a,m in increments)
rows = [poly(t0,cost,trace)]
t = t0
for a,m in increments:
    t += a
    cost += a*m*m
    rows.append(poly(t,cost,trace))
pts = list(map(Q,('0','1.02','1.75','2.2','3.36','4.02','4.923','8.195','16')))
for i,j in enumerate((3,2,1,0,1,2,3,4)):
    certify(rows[j],pts[i],pts[i+1])
certify(poly(t,cost,[Q(0)])[::-1],Q(0),1/pts[-1])
print('Bin density under risk',risk,'exceeds',mu)
