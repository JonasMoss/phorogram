# The numbers used in section 5.2 of many-knots-rate.md, on a grid of x.
import numpy as np
x=np.linspace(0,40,4000001); th=.2; et=1e-6; vr=1e-3; l0=1e-3; mu=1e-8
U=2*((1+l0+4*mu)**3/12+(th+et+1e-3)**2/(1-1e-6))+80*((3*l0)**2/6+4*et**2/l0**2)
sq=(th-et)**2/(1+x+vr)
c1=(np.maximum(x-mu,0)**3+(1-2*vr)**3)/12; c2=(1+x-vr)**3/12
low=np.minimum(c1,c2)+sq
hi=np.maximum(x-mu,0)**3/12+(1-2*vr)**3/12+(.15-et)**2/(x+vr)
print("U",U); print("least Gamma_-",low.min(),"so Gamma_- <=",U-low.min()); print("neighbour above -0.05:",hi.min())
print("largest x allowed",x[low<=U-low.min()].max())
print("(b)",(np.maximum(x-mu,0)**3/12+25/(1+x)).min()," (c)",8*(1-vr)**3/12)
