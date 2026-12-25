import numpy as np,ctypes,sys
lib=ctypes.CDLL("./tv.so"); P=ctypes.POINTER(ctypes.c_double)
def tv(y,l):
    y=np.ascontiguousarray(y,float); x=np.empty_like(y); lib.tv(y.ctypes.data_as(P),x.ctypes.data_as(P),len(y),ctypes.c_double(l)); return x
F={"linear":(lambda x:.2*x+.8*x*x,1+.8**2*4/12,2.56),"beta22":(lambda x:x*x*(3-2*x),1.2,12.),
   "tent":(lambda x:.2*x+.8*np.where(x<.4,x*x/.4,1-(1-x)**2/.6),1+1.6**2/12,1.6**2*(1/.4+1/.6))}
d=sys.argv[1]; f,R,A=F[d]; N=2**18; G=np.linspace(0,1,N+1); p=np.diff(f(G)); w=1/N
for n in(1e5,1e6,1e7,1e8):
    m0=(A*n/6)**(1/3); r=np.random.default_rng([5,int(n)]); ms=np.unique(np.round(m0*np.exp(np.linspace(-1.6,1.6,161))).astype(int))
    E=[np.arange(m+1)/m for m in ms]; pj=[np.diff(f(e)) for e in E]; pp=np.array([m*(q@q) for m,q in zip(ms,pj)]); M=R-pp+(ms-pp)/n
    o=[]
    for _ in range(40):
        q=r.multinomial(int(n),p/p.sum())/n; s=tv(q/w,n**-.5/w); C=np.r_[0,np.cumsum(q)]; S=np.r_[0,np.cumsum(s)*w]
        k=np.r_[0,np.flatnonzero(np.abs(np.diff(s))>1e-9)+1,N]; h=s[k[:-1]]; mid=(k[1:]+k[:-1])/2*w; J=np.diff(h)**2/np.diff(mid)
        # polygon through the midpoints of the string
        g=np.interp((np.arange(N)+.5)*w,mid,h); Gp=np.r_[0,np.cumsum(g)*w]
        cr=np.zeros((2,len(ms)));L=np.zeros(len(ms))
        for i,(m,e) in enumerate(zip(ms,E)):
            x=np.diff(np.interp(e,G,C)); L[i]=m*(x@x)-2*m*(x@pj[i])+R; cr[0,i]=m*(x@x)-2*m*(x@np.diff(np.interp(e,G,S))); cr[1,i]=m*(x@x)-2*m*(x@np.diff(np.interp(e,G,Gp)))
        a,b=cr.argmin(1); o.append([ms[a]/m0,L[a]/M.min(),ms[b]/m0,L[b]/M.min(),J.sum()/A,len(h)/m0])
    o=np.array(o); print(d,"%.0e m0=%.0f"%(n,m0),"string g: m/m0 %.2f loss %.3f | midpoint polygon: m/m0 %.2f loss %.3f | energy ratio %.3f (sd %.3f) pieces/m0 %.2f"%(*o[:,:5].mean(0),o[:,4].std(),o[:,5].mean()),flush=True)
