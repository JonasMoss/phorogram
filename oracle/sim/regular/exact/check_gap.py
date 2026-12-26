import numpy as np
rng=np.random.default_rng(1)
for m0,R in((100,1500),(400,500)):
    F=lambda x:3*x**2-2*x**3; n=6*m0**3/12; w=int(2.5*m0**.75); ms=np.arange(m0-w,m0+w+1)
    pts=np.concatenate([np.arange(m+1)/m for m in ms]); u,inv=np.unique(pts,return_inverse=True); off=np.cumsum([0]+[m+1 for m in ms])
    Fu=F(u); sd=np.sqrt(np.diff(Fu)/n); g=[]
    bias=np.array([-m*np.sum(np.diff(F(np.arange(m+1)/m))**2) for m in ms])
    for r in range(R):
        W=np.r_[0,np.cumsum(sd*rng.standard_normal(len(sd)))]; W-=Fu*W[-1]; Z=W[inv]
        L=np.array([b+m*np.sum(np.diff(Z[off[i]:off[i+1]])**2) for i,(m,b) in enumerate(zip(ms,bias))]); s=np.sort(L); g.append(s[1]-s[0])
    g=np.array(g)/(np.sqrt(2*1.2*m0)/n/np.sqrt(np.log(n)))
    print(m0,'P(gap<=eps)/eps',[(e,round((g<=e).mean()/e,2)) for e in(.05,.1,.2,.5)],'mean',g.mean().round(2))
