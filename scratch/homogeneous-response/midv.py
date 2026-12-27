from fractions import Fraction as Q
exec(open('phorogram/oracle/sim/homogeneous/check-area.py').read().split("for row in [")[0])
from math import sqrt,exp,pi
def pair_v(d,H,nn=10):
    h=H/mesh
    B=E=V=0
    for i in range(int(d*mesh)):
        a,b=i/mesh,(i+1)/mesh
        loss=lambda u:(b-u)*sqrt(pi*(a if u>b else b)/8)+b*max((a-u)**2,(b-u)**2)/24+b*u*u/12
        f=lambda u:u*sqrt(a/(2*pi))*exp(-loss(u))*(d-b)/(2*mesh)
        g=2*h/100*sum(f(h*j/50) for j in range(50))
        for n in range(nn):
            c=float(inner(i,(2*n+1)*H))
            B+=f(h)*c
            E+=2*n*h*f(h)*c/d
            V+=g*c/d
    return round(B,6),round(E,6),round(V+E,6)
for h in [96,64,128,80,112,48,160]:
 print(h,pair_v(1.14,h,6),flush=True)
