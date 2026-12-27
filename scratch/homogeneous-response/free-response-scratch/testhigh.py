from bridge import *
from space import spacing
d=Q('2.78')
u=Q('1.32')
mu=Q('.352')
r=Q('.83')
U0 = r+Q('1.329')*u-(2-2/u**3)/(12*mu**2)
e,j=gauss_tail(Q(4))
mini=(1-4*j/e)/2
print('EU at -4',mini.lo/I.S,'need',float(1/(d*mu)-1),float(U0))
for floor,price in [('0','8.35'),('1','8.32'),('1.5','8.24'), ('1.8','8.16'), ('2','8.08'), ('2.2','7.99'), ('2.3','7.94'), ('2.5','7.82'), ('2.55','7.78')]:
 p=Q(price)
 saving=u*spacing(Q(floor)/u**2)
 target= d*(U0-mu*p-saving)
 tg=Q(-((-target)*10**5//1),10**5)
 margin=bellman_bound(actions,I(d**3).sqrt(),I(p),I(tg))
 print(floor,price,float(tg),float(margin))
