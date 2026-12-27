exec(open('/workspace/zero-est.py').read().split('for d in')[0])
def pair(z,h,d,a):
 y=(z-h)/2
 ex=-np.sqrt(np.pi/8)*np.sqrt(z)*(z-h)-z*(z-h)**2/24-z*h*h/12
 return np.trapezoid(j(y+x-a)*j(y-x-a)*np.exp(-z*x*x/2),x)*np.exp(ex)*h*np.sqrt(z)*(d-z)/np.sqrt(2*np.pi)/2
for d in [1.1,1.6]:
 for h in np.arange(.1,1.5,.1):
  z=np.linspace(0,d,150)
  b=np.trapezoid([pair(t,h,d,0) for t in z],z); c=np.trapezoid([pair(t,h,d,h) for t in z],z)
  print(d,round(h,2),round(b,5),round(c,5),round(b+c,5))
