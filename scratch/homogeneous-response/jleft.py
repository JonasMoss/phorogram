import numpy as np
from pathlib import Path
p=Path('/workspace/phorogram/oracle/sim/homogeneous/check-area.py')
exec(p.read_text().split('for row in [')[0])
grid=np.arange(-4*256,8*256+1)
surv=np.array([survival(int(i))/S for i in grid])
def j(x): return np.interp(x,grid/256,surv)
def gain(d=1.17,h=.75):
 b=np.arange(-3,3,.0078125)[:,None]
 # use squared lengths to remove singularities
 z=(np.arange(.001,2.3,.002)**2)[None,:]
 w=z[0]*np.maximum(0,d-z[0])
 G=lambda z,t: np.exp(-np.sqrt(np.pi/8*z)*(z-h)-z*(z-h)**2/24-z*h**2/12-z*(t+(z-h)/2)**2/2)
 p=lambda z,t: j(z-h+t)*G(z,t)*h*2*.002/np.sqrt(2*np.pi)
 R=p(z,b); L=p(z,-b)
 A=j(-h-b); B=j(-b)
 # calc (w_i−w_{i-1})_+
 m=w.argsort()
 wo=w[m]
 Lt=L[:,m].cumsum(axis=1)
 Lwt=(L[:,m]*wo).cumsum(axis=1)
 atomic=np.sum(w*R*A)/256
 dis=np.sum((wo*Lt-Lwt)*R[:,m])/256
 single=np.sum(w*R*B)/256
 print('d',d,'h',h,'current n0',single/2,'directed',atomic+dis,'atom',atomic,'triple',dis,flush=True)
if __name__=='__main__':
 for h1 in [.25,.375,.5,.625,.75,.875,1,1.125,1.25,1.5]:
  gain(h=h1)
