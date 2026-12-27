from hlaw import *
a=-ai_zeros(5000)[0]/2**(1/3)
def H2(p):
 def integrand(s):
  t=s*s
  return (1-exp(-.5*(p+t)**2*t-t**3/6-2*sqrt(pi/8)*t**1.5))*sqrt(2/pi)/t
 return p+sqrt(2/pi)/2+quad(integrand,0,2)[0]
h=CubicSpline(np.arange(-8,12.01,.1),[H2(p) for p in np.arange(-8,12.01,.1)])
def W(l):
 return exp(-l**3/6)*2*quad(lambda y:exp(-l*y*y/2)*max(0,h(l-y))*h(l+y),0,8)[0]
def s(l):
 b=a*2**(2/3)
 weight=np.exp(-b*l)
 d,d1,d2,d3=[np.sum(4*weight*(-b)**k) for k in range(4)]
 mom=-d2/5-2*l*d3/35+3*l*d/28+l*l*d1/6+l**3*d2/15-l**5*d1/30+l**7*d/140
 return l/4*W(l)*np.array([l*d,mom])
for i in np.arange(-5,5,.5):print(i,h(i),H(i,2))
for l in np.arange(.1,3,.2):print(l,s(l),W(l))
print(quad_vec(s,.05,6)[0])
