import numpy as np
rng=np.random.default_rng(719)
n=2000
t=np.arange(1,n*3+1)/n
st=[]
for i in range(300):
 x,y=rng.normal(size=(2,512,len(t))).cumsum(2)/n**.5
 xx=x-t*t; yy=y-t*t
 p=np.zeros((len(x),1))
 for j in range(7):
  a=(xx-t*p).argmax(1);b=(yy+t*p).argmax(1);r=np.arange(len(a))
  p=((xx[r,a]-yy[r,b])/(t[a]+t[b]))[:,None]
 u=t[a];w=t[b]
 X=(x[r,a]*w+y[r,b]*u)/(u+w)
 s=X-u*w
 st.append(np.array([s,X,X**3,u*w,u**2+w**2,s**3,u,w, u**3*w**3, s*u*u*w*w, np.sqrt(u*w/(u+w)), (X+.5826/np.sqrt(n))**3]))
print(np.hstack(st).mean(1),np.hstack(st).std(1)/np.sqrt(512*300))
