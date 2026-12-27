import sympy as s
p,r,x,f,g,t,a=s.symbols('p r x f g t a')
def d(y,n=1):
 if n==0:return y
 return d(s.expand(s.diff(y,p)+s.diff(y,r)*(p-r**2/2)+s.diff(y,f)*(g-r*f)/2+s.diff(y,g)*((4*x+2*p)*f-r*g)/2),n-1)
def integrate(y):
 U=[(g*g-(2*p+4*a)*f*f)/4]
 V=[-f*f/2]
 W=[]
 for j in range(1,6):
  U.append(s.expand((j*(-(f*g if j==1 else (j-1)*V[j-2])-4*p*U[j-1])+a**j*(g*g-(2*p+4*a)*f*f-j*f*g/a))/(4+8*j)))
  V.append(-(a**j*f*f+j*U[j-1])/2)
  W.append(-a**(j-1)*f*g-(j-1)*V[j-2]-4*U[j]-2*p*U[j-1])
 return s.expand(sum(w*{(2,0):U,(1,1):V,(0,2):W}[i,j][k] for (i,j,k),w in s.Poly(s.expand(y),f,g,x).terms()))
def m(k):
 return integrate(sum(s.binomial(k,j)*x**(k-j)*d(f,j)**2 for j in range(k+1)))
if __name__=='__main__':
 for k in range(4):print('dp',k,d(f,k))
 for k in [0,3]:
  z=s.expand(-d(m(k)).subs({x:a,a:s.S(1)/2}).subs(a,s.S(1)/2))
  print('m',k,z)
  print('sym',s.collect(z,r))
  print('noderiv',s.collect(m(k).subs(a,s.S(1)/2),r))

