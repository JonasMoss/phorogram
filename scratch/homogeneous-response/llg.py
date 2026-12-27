exec(open('/workspace/coreg.py').read().split('for d in np.arange')[0])
def gm(v,k=1.0543):
 return (4/3)*k*(6*v/k)**.25
def up(p,k=1.0543,m=.3405):
 v=op.minimize_scalar(lambda v:-(.83+gm(v,k)-2*v-p*max(1/sqrt(12*v),m)),bounds=(.001,.83),method='bounded')
 return -v.fun, v.x
for p in [0,.2,.5,1,1.5,2,2.5,3,4,5,6,7,8,9,10,11,12,13,13.35]:
 r=op.minimize(lambda v:-score(v[0],v[1],9,p),[2,.65],bounds=[(.1,4),(.01,4)])
 print(p,up(p),r.x,-r.fun,-r.fun-up(p)[0])
for d in [1,1.5,1.8,2,2.2,2.4,2.5,2.6,2.632]:
 for p in np.arange(4,15,.05):
  r=op.minimize_scalar(lambda b:-score(d,b,9,p),bounds=(.1,6),method='bounded')
  if -r.fun>=up(p)[0]: break
 n,c,B=comp(r.x,9);print('floor',d,'price',p,'b',r.x,'margin',-r.fun-up(p)[0], 'cross',c*sqrt(d),gm(B*d*d))
