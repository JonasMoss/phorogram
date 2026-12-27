from math import *
from scipy.integrate import quad
def moment(p,k):
 # p^k m^((p-1)*k) s^k
 return p**k*2**(-p*k)*gamma(2+(p-1)*k)*gamma(1+(p+1)*k)/gamma(2+p*k)
for p in (1.1,1.5,1.75,2,2.2,2.5,3,4,5,8):
 q=p/(p-1)
 b=quad(lambda x:(x*(1-x))**2/(1-(x**q+(1-x)**q)**(2/q)),0,1)[0]*12
 u=(sum(comb(int(p+1),j)*moment(p,j/(p+1))*moment(p,1-j/(p+1)) for j in range(int(p+2)))/p)**(2/p)
 print(p,b,u,b*2*u,.1129754*(32/7/(2*b*u))**(1/3))
