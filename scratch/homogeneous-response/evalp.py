exec(open('/workspace/pairfit.py').read().split('for q in [')[0])
x=x[:,None]
def bound(d,h,J=js):
 z=(np.arange(120)+.5)*d/120
 q=z-h
 vec=h*np.sqrt(z/(2*pi))*(d-z)*np.exp(-sqrt(pi/8)*q*np.sqrt(z)-z*q**2/24-z*h*h/12)
 return .25*d/120*.02*np.sum(vec* np.sum(J(x+q/2)*J(-x+q/2)*np.exp(-z*x*x/2),axis=0))
for d in [.74,.75,.8,1,1.3,1.4,1.58,1.9,2.61]:
 print(d,end=' ')
 for J in [lambda x:j(x,.64),lambda x:np.maximum(j(x,1),j(x,.444444)),js]:
  r=minimize_scalar(lambda h:-bound(d,h,J),bounds=(.05,2.5),method='bounded')
  print('h',round(r.x,3),round(-r.fun,6),round(bound(d,.8,J),6),end='; ')
 print()
