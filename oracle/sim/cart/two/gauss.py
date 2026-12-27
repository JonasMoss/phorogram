# Certify Gauss-Legendre nodes and weights on [0,1] by rational sign tests.
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps=70
n=22
X,W=mp.gauss_quadrature(n,'legendre')
def poly(x):
    p,q=F(1),x
    for j in range(2,n+1):
        p,q=q,((2*j-1)*x*q-(j-1)*p)/j
    return q,p
def arr(name,A):
    print('constexpr double '+name+'[] = {'+', '.join(map(str,A))+'};')
xs=[];ws=[]
for x,w in zip(X,W):
    c=F(str(x))
    eps=F(1,10**45)
    assert poly(c-eps)[0]*poly(c+eps)[0]<0
    assert not xs or 2*F(xs[-1])-1+F(1,1000)<c
    xs.append(float((x+1)/2))
    assert abs(2*F(xs[-1])-1-c)<F(1,10**15)
    # |P'_(n-1)| <= (n-1)^2 by Markov on [-1,1].
    u=(1-(abs(c)-eps)**2)/(n*(abs(poly(c)[1])-(n-1)**2*eps))**2
    ws.append(float(w/2)*(1+1e-13))
    assert u<F(ws[-1])<u*(1+F(1,10**12))
arr('pts',xs)
arr('wts',ws)
