from pathlib import Path
path=Path('/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py')
exec(path.read_text().split('actions = make_actions()')[0])
import numpy as np
actions=make_actions()
print("actions ready",flush=True)
abc=np.array([[[x.lo/S for x in a[:-1]] for a in row] for row in actions])
weig=np.array([[[x/S**3 for x in a[-1]] for a in row] for row in actions])
pw=np.array([x/S for _,x in za])
y=np.arange(-40,41)/8
def bell(d,p):
    t=d**1.5
    a,b,f,e,l,c=abc.transpose(2,0,1)
    base=(a-.5)[:,:,None]*y**2+(b+t*l)[:,:,None]*y+(f+t*e-t*t*c-p)[:,:,None]
    w=y*0; alpha=0
    for _ in range(18):
        out=pw@(base+((weig@w)-alpha*l)[:,:,None]).max(axis=1)
        w=out-out[40]
        alpha+=out[40]/1.3
    return alpha/d
from scipy.optimize import minimize
r=.8255
m0=1.1661/3.3
for p in [.32,.4,.5,.58,.6,.7,.8,.85,.88,.89,.90,.91,.92,.93,.94,.95,1.0]:
 def obj(x):
    w,u=x
    b=2-2/u**3
    return (3-2*w)*r+w*1.329*u-(9/16*w*b*(p*(3-2*w))**2)**(1/3)
 x=minimize(obj,[.65,1.12],bounds=[(0,1),(1,1.4)],tol=1e-9)
 w,u=x.x
 bound=min(x.fun,3*r-3*m0*p)
 print(p,*[round(v,6) for v in (w,u,bound)],'margins',*[round(bell(d,p)-bound,7) for d in [.93,.94,.945,.95,.96]], flush=True)
