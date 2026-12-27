from integrate import *
def extra(t,version=1):
 z=1-8/(3*pi)
 x=t*sqrt(2+(1-z)*t+(t/pi)**2)
 if x<.05:return lower(t)
 # Kxx(s)=[cosh(x)-cosh(x*(2s-1))]/(2x*sinh(x))
 mean=(1/tanh(x)-1/x)/(2*x)
 mmax=tanh(x/2)/(2*x)
 var=(.5+.25*sinh(2*x)/x-(sinh(x)/x)**2)/(2*x*sinh(x))**2
 vargain=3*(1-z)*var/(4*mmax)
 # norm covariance improvement via integral
 a=3*(1-2*tanh(x/2)/x)/x**2
 arho=(1/tanh(x)+1/x-2*it.quad(lambda s:s/tanh(x*s),0,1)[0])/(2*x)
 gain2=z*(a-3*arho)
 # J integral instead use independent coefficients E V/(pi²*9)+8/9/Pi² E(projection onto sin,cos) <= (V-8/9*....)/π²
 # sin coefficient bounded by norm mean + trace projection onto K; cos coefficient 0 mean, var ≤ ...
 # mean projection deficit by gap of Cauchy
 vg=(1-z)*3*(mean-it.quad(lambda s:sqrt((cosh(x)-cosh(x*(2*s-1)))/(2*x*sinh(x))),0,1)[0]**2)
 gain3=8/9/pi**2*(z*(3*mean-3*(1/(pi*pi+x*x)+2*it.quad(lambda s:np.cos(pi*s)*(np.cos(pi*s)+(sinh(x*s)-sinh(x*(1-s)))/sinh(x)),0,1)[0]/(pi*pi+x*x))))
 return lower(t)*exp((vargain if version==1 else vg if version>=2 else 0)*t**3/2+(gain2*t**3/2 if version>=3 else 0)+(gain3*t**4/2 if version>=4 else 0))
for ver in range(5):
 calc(2,lower=lambda t:extra(t,ver))

