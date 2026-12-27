exec(open('/workspace/zext.py').read().split('if __name__')[0])
def rank(par,d=2.546,show=False):
 rho,A,B,g=par
 t,T,H,F,k,c,el,ol,r=score(rho,r=rho,d=d,a0=A,b0=B,g=g,gr=200)
 U=r@r; e=r/np.sqrt(U); D=(e**2)@ol; sigma=np.linalg.norm((ol-D)*e)
 M=np.linalg.norm(el);J=el.sum()
 rem=sigma*sigma/(D-6*U)
 L,U1=np.linalg.eigh([[D,sigma],[sigma,rem]])
 t0=(t,T,H,F,k,c,np.array([M,J-M]),L,np.sqrt(U)*U1[0])
 f=fj(t0)
 if show:print(par, f, 'U,D,σ,M,J,rem', U,D,sigma,M,J,rem)
 return -f[0]
for d in [2.546,2.54,2.535]:
 rank([.99,.97,.64,4],d,True)
 for p in [[.995,1,.65,3],[.995,1,.65,2.9],[.99,1,.645,4],[.99,1,.63,3],[.995,1,.65,4]]:
  print(p,-rank(p,d))
