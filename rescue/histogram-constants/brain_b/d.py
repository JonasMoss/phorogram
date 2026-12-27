import numpy as np
from scipy.integrate import quad
from scipy.special import kv
for D in [.1,1,2]:
 a=quad(lambda q:q**(-1.5)*np.exp(-(D-q)**2/(2*q)),0,np.inf)[0]
 print(D,a,np.sqrt(2*np.pi)/D)
