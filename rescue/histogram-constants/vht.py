import numpy as np
rng=np.random.default_rng(719)
n=400
t=np.arange(1,n*3+1)/n
st=[]
for i in range(60):
 x,y=rng.normal(size=(2,512,len(t))).cumsum(2)/n**.5
 xx=x-t*t; yy=y-t*t
 p=np.zeros((len(x),1))
 for j in range(7):
  a=(xx-t*p).argmax(1);b=(yy+t*p).argmax(1);r=np.arange(len(a))
  p=((xx[r,a]-yy[r,b])/(t[a]+t[b]))[:,None]
 u=t[a];w=t[b]
 X=(x[r,a]*w+y[r,b]*u)/(u+w)
 s=X-u*w
 st.append(np.array([s,X,X**3,u*w,u**2+w**2,s**3,u,w]))
v=np.hstack(st)[1]+.5826/n**.5;print(v.mean(),(v**2).mean(), (v**3).mean(),np.median(v),2*np.mean((v**3)*(v<np.median(v))))
e=np.hstack(st)[0]+.5826/n**.5
np.savez('vht.npz',X=v,F=e)
for h in [0,.01,.025,.05,.1,.15,.2,.25,.3,.4,.5,.7]:
 y=np.arange(.0025,4,.005)
 l=np.array([(6*r*np.maximum(0,v-r)*(4*r*r*e-2*r**3<=h)).mean() for r in y])
 print(h,l.sum()*.01-h)
