import numpy as np
from numpy import pi,cos,sin,sqrt,exp,log
for w in [2.4,2.6,2.8,2.9,3,3.1,3.14,3.5,4,4.5,5,6,12,60]:
 x=np.arange(.0001,w,.0002)
 s=np.sinc(x/(2*pi)); a=s**2
 z=sqrt(12)*(s-cos(x/2))/x
 # H: ramp at endpoint; transform of ramp at edge is (1-sinc)/ω
 H=(1-s)/x/s
 def av(r):return r.sum()*.0002/pi
 v=av(a**2)
 q=av(z**2*a**2)
 kp=av((x*z*a)**2)
 print(w,'base',round(v,4),'z',round(q,4),'sd',round(sqrt(q),4),'H',round(sqrt(av(H**2*a**2)),4),'deriv',round(sqrt(kp/q),4),'alias',round(1/np.sinc(w/pi),3))
