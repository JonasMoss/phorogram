from scipy.special import ndtri
import numpy as np
for d in np.arange(1.25,2.21,.05):
    e=np.linspace(.00001,1-d*(1.96394-.6)/3.18,200)
    sd=(d/40)**.5
    a,b=np.array([1.,1.])[:,None]
    loss=sd*.399*np.exp(-.5*ndtri(e)**2)
    E=e**2/(np.sqrt(12*.60)-d)
    for _ in range(10):
        b=(1+e/2-6*a*loss/d**2)/(1-e)
        a=(1-e)+d/4*E-3*d/4*b*loss
    R=d*d*((2*b-b*b)*(1-e)/12+b*e/4)+(4*a*(1-e)-2*a*a)/(3*d)-a*b*loss+2*a/3*E
    k=np.argmin(R)
    print(round(d,2),*(round(v[k],4) for v in [R,e,a,b]))
