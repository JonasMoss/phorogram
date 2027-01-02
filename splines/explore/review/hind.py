# Linear splines: design oracles and hindsight oracles, equal and free knots. Local search, so the free
# losses are upper bounds on the true minima. Candidate knots on a grid of G cells.
import numpy as np,sys,time
G=200; t=np.linspace(0,1,G+1); Q=40
g=(np.arange(G*Q)+.5)/(G*Q)
def nd(x,m,s):return np.exp(-(x-m)**2/2/s/s)/s/np.sqrt(2*np.pi)
D={'3x^2':(lambda x:3*x*x,None),'Beta(2,2)':(lambda x:6*x*(1-x),None),'Beta(4,8)':(lambda x:1320*x**3*(1-x)**7,None),
'two peaks .3/.1 .75/.03':(lambda x:.7*nd(x,.3,.1)+.3*nd(x,.75,.03),None),'.9+.1N(.5,.02)':(lambda x:.9+.1*nd(x,.5,.02),None)}
cum=lambda v:np.concatenate([[0],np.cumsum(v.reshape(G,Q).sum(1))])/(G*Q)
def hats(Phi,mass,K):   # K: batch x (m+1) grid indices; Phi = int_0^t F
  P=Phi[K];T=t[K];s=np.diff(P,axis=1)/np.diff(T,axis=1)
  z=np.zeros((len(K),1));return np.concatenate([s,z+mass],1)-np.concatenate([z,s],1)
def gram(K,mom):  # int w phi phi' from cumulative moments (w,xw,x^2w)
  T=t[K];h=np.diff(T,axis=1);m=K.shape[1]
  d=[np.diff(q[K],axis=1) for q in mom];a,b=T[:,:-1],T[:,1:]
  LL=(b*b*d[0]-2*b*d[1]+d[2])/h**2;RR=(a*a*d[0]-2*a*d[1]+d[2])/h**2;LR=(-a*b*d[0]+(a+b)*d[1]-d[2])/h**2
  M=np.zeros((len(K),m,m));i=np.arange(m-1)
  M[:,i,i]+=LL;M[:,i+1,i+1]+=RR;M[:,i,i+1]=LR;M[:,i+1,i]=LR;return M
one=np.ones(G*Q);leb=[t,t**2/2,t**3/3]
def setup(f):
  v=f(g);v=v/v.mean();mom=[cum(v),cum(v*g),cum(v*g*g)];return dict(mom=mom,Phi=t*mom[0]-mom[1],n2=(v*v).mean())
def expected(S,n):
  def L(K):
    M=gram(K,leb);c=hats(S['Phi'],1,K);A=gram(K,S['mom']);R=np.linalg.solve(M,np.concatenate([c[:,:,None],A],2))
    pf=(c*R[:,:,0]).sum(1);return S['n2']-pf+(np.trace(R[:,:,1:],axis1=1,axis2=2)-pf)/n
  return L
def realized(S,X):
  F=np.searchsorted(np.sort(X),t,side='right')/len(X)
  xs=np.concatenate([[0],np.cumsum(np.sort(X))])/len(X);Phi=t*F-xs[np.searchsorted(np.sort(X),t,side='right')]
  def L(K):
    M=gram(K,leb);b=hats(Phi,1,K);c=hats(S['Phi'],1,K);r=np.linalg.solve(M,b[:,:,None])[:,:,0]
    return S['n2']+(r*b).sum(1)-2*(r*c).sum(1)
  return L
def equal(L,mx=60):
  ks=[np.round(np.linspace(0,G,m+1)).astype(int) for m in range(1,mx+1)]
  v=[L(k[None])[0] for k in ks];i=int(np.argmin(v));return v[i],ks[i],v
def search(L,K):
  best=L(K[None])[0]
  while True:
    C=[];used=set(K.tolist());free=np.array([j for j in range(1,G) if j not in used]);m=len(K)
    def ev(B):
      B=np.sort(B,1);v=L(B);i=int(np.argmin(v));return v[i],B[i]
    c=[ev(np.concatenate([np.repeat(K[None],len(free),0),free[:,None]],1))]
    if m>2:
      c.append(ev(np.array([np.delete(K,i) for i in range(1,m-1)])))
      B=np.concatenate([np.concatenate([np.repeat(np.delete(K,i)[None],len(free),0),free[:,None]],1) for i in range(1,m-1)]);c.append(ev(B))
    v,k=min(c,key=lambda z:z[0])
    if v<best-1e-9*abs(best)-1e-13:best,K=v,k
    else:return best,K
rng=np.random.default_rng(1);reps=int(sys.argv[1])
for name,(f,_) in D.items():
  S=setup(f);cdf=np.cumsum(f(g));cdf/=cdf[-1]
  for n in (200,1000,10000):
    t0=time.time();L=expected(S,n);e,ke,_=equal(L);a=search(L,ke);b=search(L,np.array([0,G]));fr,kf=min(a,b,key=lambda z:z[0])
    R=[]
    for r in range(reps):
      X=np.interp(rng.random(n),cdf,g);H=realized(S,X);he,khe,v=equal(H)
      h,kh=min(search(H,khe),search(H,kf),key=lambda z:z[0])
      R.append([v[len(ke)-2],H(kf[None])[0],he,h,len(khe)-1,len(kh)-1])
    R=np.array(R);m=R.mean(0);se=R[:,3].std()/reps**.5
    print(f'{name:24s} n={n:5d} design: equal {e:.3g} (m={len(ke)-1}), free/equal {fr/e:.3f} (m={len(kf)-1}) | hindsight equal/design equal {m[2]/m[0]:.3f} (m={m[4]:.1f}), hindsight free/design free {m[3]/m[1]:.3f} (se {se/m[1]:.3f}) (m={m[5]:.1f}), hindsight free/hindsight equal {m[3]/m[2]:.3f}; check MC/exact on free grid {m[1]/fr:.2f}  [{time.time()-t0:.0f}s]',flush=True)
