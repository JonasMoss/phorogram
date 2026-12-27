import sympy as s
R=s.Rational
p,r=s.symbols('p r')
def d(y,n=1):
 if n==0:return y
 return d(s.expand(s.diff(y,p)+s.diff(y,r)*(p-r**2/2)),n-1)
def red(y):
 y=s.expand(y)
 top=s.degree(y,r)
 for j in range(top,0,-1):
  z=d(r,j-1)
  u=s.Symbol(f"R{j-1}")
  y=s.expand(y + (u-z)*y.coeff(r,j)/z.coeff(r,j))
 return y
r0=2*r
I=[4*d(r,j)**2 for j in range(4)]
M0=I[1]/4+d(r0,3)/6
M1=(I[2]+d(I[1],2))/24 +d(r0,5)/30
M2=I[3]/60+(d(I[2],2)+d(I[1],4))/120 +d(r0,7)*R(1,2)*(R(4,30*140)+R(4,60*5))
S=-6*p*M1-3*d(M0)+15*M2+12*d(M1,2)-R(4,5)*d(p*r0,5)-d(r0,7)/140
for i in [*I[1:],M0,M1,M2,S]: print(red(i))
def exp_red(y):
 y=s.expand(y)
 for j in range(s.degree(y,r),0,-1):
  z=s.expand(r**j-d(r**(j-1)))
  a=s.expand(y.coeff(r,j)/z.coeff(r,j))
  y=s.expand(y - a*z + s.diff(a,p)*r**(j-1))
 return y
for i in [2*d(r,2),-d(S),d(r,8),p**3]: print('exp',exp_red(i))
def E_T(n):
 z=s.S(1)
 for _ in range(n): z=d(z)-r*z/2
 print(n,exp_red(z))
for n in [2,4,6,8,10,12]: E_T(n)
