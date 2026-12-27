exec(open('/workspace/pairfit.py').read().split('for q in [')[0])
def outer(b,s):
 q=(b+4*s*s)*s
 M=q*(q*q+5)/(q**4+6*q*q+3)
 return np.where(b+2*s*s>0, np.maximum(0,2*(b*ndtr(b*s)+(b+4*s*s)*M*np.exp(-b*b*s*s/2)/sqrt(2*pi))),0)
def o(b):
 return np.maximum.reduce([outer(b,s) for s in [.6,.8,1,1.2]])
def bound(d,h=.8,g=64,J=o):
 l=np.arange(0,d,1/g);r=l+1/g;q=l-h
 x=np.arange(0,1.6,1/g)[:,None]
 vec=h*np.sqrt(l/(2*pi))*(d-r).clip(min=0)*np.exp(-sqrt(pi/8)*(r-h)*np.where(r<h,np.sqrt(l),np.sqrt(r))-r*np.maximum(q**2,(r-h)**2)/24-r*h*h/12)
 return .5/g**2*np.sum(vec* np.sum(J(-x-1/g+q/2)*J(x+q/2)*np.exp(-r*(x+1/g)**2/2),axis=0))
for d in [.74,.75,.8,1,1.2,1.24,1.28,1.3,1.32,1.35,1.38,1.40,1.42,1.58,1.9,2.6]:
 print(d,*[round(bound(d,g=g),7) for g in [32,64,128,512]])
