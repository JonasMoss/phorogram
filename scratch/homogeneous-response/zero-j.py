exec(open('/workspace/zero-est.py').read().split('for d in')[0])
oldj=j
def jt(v,h=.25,steps=18):
 r=np.linspace(.01,10,500); f=lambda x,t:np.exp(-x*x/(2*t))/np.sqrt(2*np.pi*t)
 z=2*r/(h/2)*f(r-v*h/2,h/2)
 t=0
 for k in range(1,steps+1):
   t=max(t,np.sum(z*(1-np.exp(-2*max(0,v+k*h)*r)))*.02)
   z=z@(f(r[None,:]-r[:,None]-(v+k*h)*h,h)*(1-np.exp(-2*r[None,:]*r[:,None]/h)))*.02
 return t
for v in np.arange(-1.8,2.1,.2):
 print(round(v,2),oldj(v),jt(v), jt(v)/oldj(v))
