exec(open('/workspace/lcorr.py').read().split('for p in [')[0])
def cross(d,b):
 return 2*sqrt(2*b/pi)*(1-b/(6*(d+b)))
def cmpare(d,b,p,a=None,k=1):
 D=d+b;r=b*x;s=b*y;h=d+r+s
 u=1 if a is None else 1-8*sp.special.owens_t(a/sqrt(2),sqrt(3))
 w=1 if a is None else sp.special.erf(a/2)
 e=0 if a is None else exp(-a*a/4)
 n=d+2*(r+s)+sqrt(2*d)*e*(np.sqrt(r)+np.sqrt(s))-pi*u*np.sqrt(r*s)
 rec=(1-(1-h/D)**(k+1))/h
 N=(n*rec).mean()
 B=D**2/12+b**2/16
 return (N-p)/D + w*cross(d,b) - B
for d,b in [(1.5,2.6),(2.632,1.968),(2.5,2),(2.4,2.1),(2.2,2.2),(.74,.222)]:
 a=None if d>1 else .6
 p=0 if a else 11.5 if d<2 else 12.4
 print(d,b,p,'comparators', [cmpare(d,b,p,a,k) for k in [1,3,5,7,9,101]],'goal',up(p)[0])
print(comp(.3,.6))
print(1-8*sp.special.owens_t(.6/sqrt(2),sqrt(3)))
