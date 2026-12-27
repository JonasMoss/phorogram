from math import *
Piso=1.9935
for d,alpha in [(1.14,2.378),(1.15,2.384),(1.16,2.391),(1.16,2.406),(1.17,2.413)]:
 p=alpha/d
 print('d,p',d,p)
 for st in [0,1]:
    opt=(-1,)
    for k in range(100,125):
       u=k/100
       s=u**-3
       x=d/u**2
       A=0.03622+.091*(x-1.14)+.065*(x-1.14)**2
       V=.01424*(x/1.14)**2
       T=.00530/x
       U=.0081*exp(-4*(x-1.14))
       B=d*d/(u*3.1)
       r=.8255
       v=(r/3 if st else d*d/12)
       lhs=p-r+2*(1-s)*v+B*(s*p+(1-s)*r-(1-s)**2*v-(Piso-V+T)/u**2)
       rhs=u*(1.329-A)
       opt=max(opt,(round(lhs-rhs,6),u,U))
    print(st,opt)
