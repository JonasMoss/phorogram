from jleft import *
def V(h=.75,d=1.17,r=.0):
 z=np.arange(.002,d,.004)[None,:]
 b=np.arange(-3,3,.015625)[:,None]
 w=z[0]*(1-z[0]/d)
 G=np.exp(-np.sqrt(np.pi/8*z)*(z-h)-z*(z-h)**2/24-z*h**2/12-z*(b+(z-h)/2)**2/2)
 R=j(z-h+b-r)*j(-b-r)*G*h*.004/np.sqrt(2*np.pi*z)
 return np.sum(R*w)/128
for r in np.arange(.025,1.1,.05):
 v,h=max((V(h=h,r=r),h) for h in np.arange(.15,1.1,.05))
 print('r',round(r,2),'h',round(h,2),'V',round(v,5),flush=True)
