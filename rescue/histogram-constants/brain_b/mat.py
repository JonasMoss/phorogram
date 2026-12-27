import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize
def I(l,r):return quad(lambda p:(p*(1-p))**2/(1-l*(p*p+(1-p)**2-2*r*p*(1-p))),0,1)[0]
def mat(l,r,k=103/60*7/16):return 1/(12*I(l,r))*l*(1-r*r)/(1+r*k)
for k in [.75104167,.8,.85,.9,.95]:
 res=minimize(lambda a:-mat(*a,k),(.8,0),bounds=((0,.999),(-.999,.999)))
 print(k,res.x,-res.fun)
