from math import exp,erfc,sqrt,pi
def F(a,b,z,d,r):
 A=d*d*(2*b-b*b)/12+2*a*(2-a)/(3*d)
 D=d*d*(b+b*b)/12-4*a/(3*d)
 s=a*b*sqrt(d/40)
 return A-s*(exp(-z*z/2)/sqrt(2*pi)-z*erfc(z/sqrt(2))/2)-3*(D-z*s)**2*(sqrt(12*r)-d)/(8*a)
def opt(d,r):
 x=[.74,1.26,.90]
 for j in range(160):
    k=j%3
    x[k]=max([x[k]+sgn*.1*.9**(j//3) for sgn in [-1,0,1]],key=lambda v:F(*(x[:k]+[v]+x[k+1:]),d,r))
 return F(*x,d,r),x
for d in [1.6,1.63,1.65,1.67,1.68,1.69,1.7]:
 r=.55
 for _ in range(15):
    r,x=opt(d,r)
 print(d,r,x)
