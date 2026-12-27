import sympy as s
p,r,x,f,g=s.symbols('p r x f g')
def d(y,n=1):
 if n==0:return y
 return d(s.expand(s.diff(y,p)+s.diff(y,r)*(p-r**2/2)+s.diff(y,f)*(g-r*f)/2+s.diff(y,g)*((4*x+2*p)*f-r*g)/2),n-1)
def reduce_integral(y):
 y=s.expand(y)
 for k in range(s.degree(y,r),0,-1):
  h=y.coeff(r,k)*r**(k-1)*2/(k+1)
  y=s.expand(y+d(h)-r*h)
 return y
U=[(r*r-2*p)/4]
V=[-s.S(1)/2]
W=[]
for j in range(1,7):
 U.append(s.expand(j*(-(r if j==1 else (j-1)*V[j-2])-4*p*U[j-1])/(4+8*j)))
 V.append(-j*U[j-1]/2)
 W.append(-(r if j==1 else (j-1)*V[j-2])-4*U[j]-2*p*U[j-1])
def integrate(y):
 return s.expand(sum(w*{(2,0):U,(1,1):V,(0,2):W}[i,j][k] for (i,j,k),w in s.Poly(s.expand(y),f,g,x).terms()))
def m(k):
 return integrate(sum(s.binomial(k,j)*x**(k-j)*d(f,j)**2 for j in range(k+1)))
def weighted(y):
 return reduce_integral(-d(y))
for k in range(4):
 print('m',k, m(k))
 print('final',k,weighted(m(k)))
print('m0',-d(m(0)))
print('l3',reduce_integral(d(m(0),4)))
print('l6',reduce_integral(-d(m(0),7)))
print('F^3',weighted(U[3]))
print('F H²', weighted(integrate(x*d(f,2)**2)))
print('U',U[:4])
j=1
for k in range(1,9):
 j=s.expand(d(j)-r*j/2)
 print('deriv',k, reduce_integral(j))
