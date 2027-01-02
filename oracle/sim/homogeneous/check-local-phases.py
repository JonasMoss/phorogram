"""Four unit lattices in the radius-six test in knot-noise.md."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

scale = 10**8
normal_lo, normal_hi = Q('.3989422'), Q('.3989423')
assert 2*Q('3.141593')*normal_lo**2 < 1 < 2*Q('3.1415926')*normal_hi**2

# Bound the unnormalised probability, first and second moments on [0,z].
def primitive(z):
    def integrals(n):
        s = [Q(0)]*3
        v = Q(1)
        for i in range(n+1):
            for k in range(3):
                s[k] += v*z**(k+1)/(2*i+k+1)
            v *= -z*z/(2*(i+1))
        return s
    return list(zip([normal_lo*x for x in integrals(19)],
                    [normal_hi*x for x in integrals(20)]))

def ceil(q):
    return -(-scale*q//1)

def cells(cuts):
    """Upper mass, conditional mean bounds and upper conditional second moment."""
    a = primitive(Q(0))
    ans = []
    for b in [primitive(q) for q in cuts] + [[(Q(1,2),)*2,(normal_lo,normal_hi),(Q(1,2),)*2]]:
        (p,q),(m,n),(v,w) = [(r-y,s-x) for (x,y),(r,s) in zip(a,b)]
        assert 0 < p <= q and 0 <= m <= n and 0 < v <= w
        if a == [(0,0)]*3:
            ans.append((ceil(2*q),0,0,ceil(w/p)))
        else:
            ans.append((ceil(q),-ceil(-m/q),ceil(n/p),ceil(w/p)))
            ans.append((ceil(q),-ceil(n/p),ceil(-m/q),ceil(w/p)))
        a = b
    return ans

A = cells([Q(3,8),Q(9,8)])
B = cells([Q(3,5)])
U = (scale,0,0,scale)
p,u,v,w = zip(*(A+B+[U]))
missing = len(A)+len(B)
central = range(len(A))
outer = range(len(A),missing)

# Upper conditional second moment of a sum of four normals, times scale^2.
def bound(indices):
    t = sum(scale*w[i] for i in indices)
    for k,i in enumerate(indices):
        for j in indices[:k]:
            t += 2*max(u[i]*u[j],u[i]*v[j],v[i]*u[j],v[i]*v[j])
    assert t>=0
    return t

S = {ix:bound(ix) for ix in product(range(missing+1),repeat=4)}
total = 0
# The ten observed cells a,...,j start at -5/4. The four costs include
# the factor 32 from quarter lengths and the window mean.
for b,c,d,e,f,g,h,i in product(central,repeat=8):
    P = p[b]*p[c]*p[d]*p[e]*p[f]*p[g]*p[h]*p[i]
    j0 = 4*(S[b,c,d,e]+S[f,g,h,i])
    j1 = 4*S[c,d,e,f]
    j2 = 4*S[d,e,f,g]
    j3 = 4*S[e,f,g,h]
    for a in outer:
        t1 = j1 + S[missing,missing,a,b]
        t2 = j2 + 2*S[missing,a,b,c]
        t3 = j3 + 3*S[a,b,c,d]
        for j in outer:
            val = min(j0,t1+3*S[g,h,i,j],t2+2*S[h,i,j,missing],t3+S[i,j,missing,missing])
            total += P*p[a]*p[j]*val

floor = Q('1.9')
answer = floor**2/12 + Q(total,32*scale**12)/floor
assert answer < Q('.5983')
print('Phase upper bound (millionths)',-(-10**6*answer//1))
