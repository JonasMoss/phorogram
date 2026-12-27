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
for d in [.7,.8,.85,.9,.95,1,1.05,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,1.9,2.,2.1,2.2,2.3,2.4,2.5,2.546]:
    print(d,*(round(bell(d,p),4) for p in [0,.2,.4,.5,.6,.7,.8,.9,1,1.2,1.4,1.6,1.8]),flush=True)
