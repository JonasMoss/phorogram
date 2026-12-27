import numpy as np
rng=np.random.default_rng(719)
n=400
t=np.arange(1,n*3+1)/n
st=[]
for i in range(60):
 x,y=rng.normal(size=(2,512,len(t))).cumsum(2)/n**.5
 xx=x-t*t; yy=y-t*t
 p=np.zeros((len(x),1))
 for j in range(15):
  a=(xx-t*p).argmax(1);b=(yy+t*p).argmax(1);r=np.arange(len(a))
  p=((xx[r,a]-yy[r,b])/(t[a]+t[b]))[:,None]
 u=t[a];w=t[b]
 X=(x[r,a]*w+y[r,b]*u)/(u+w)
 s=X-u*w
 st.append(np.array([s,X,X**3,u*w,u**2+w**2,s**3,u,w]))
v=np.hstack(st)[1]+.5826/n**.5;print(v.mean(),(v**2).mean(), (v**3).mean(),np.median(v),2*np.mean((v**3)*(v<np.median(v))))
