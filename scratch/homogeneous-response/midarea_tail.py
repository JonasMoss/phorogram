import math
from math import *
for K in [3,3.5,3.75,4,4.25,4.5,4.75,5]:
 v=1
 for i in range(5,40):
  a=i/100; q=(sqrt(4*a*a+6*K)-2*a)/3
  T=4*exp(-2*q*(K-q*q/2-a*q))*(K/(2*q)+2/(2*q)**2)*2/a/1.12
  if T<v:v=T;best=(a,q)
 print(K,v,best)
