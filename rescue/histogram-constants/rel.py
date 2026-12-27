from finalb import *
def density(t):
 k=sqrt(2+8*t/(3*pi)+t*t/(pi*pi))
 return g(t,k)
r=2
b=r*r/12+quad(lambda t:(t*t-r*r)*density(t)/sqrt(t)/(12*pi),0,r)[0]+quad(lambda t:(t*t-r*r)*up(t)/sqrt(t)/(12*pi),r,14)[0]
q=.25-quad(lambda t:l(t)*density(t)/sqrt(t)/pi,0,4)[0]
print(b,q,3*(b*q*q/4)**(1/3))
