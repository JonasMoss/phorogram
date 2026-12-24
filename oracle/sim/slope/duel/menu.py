"""Same menu as the width rule on main (grid, budget, width cap): its own residual, a cross-validated spline target, and the best fit in the menu."""
import os,sys;D=os.environ.get('PEN',os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../penalized'));sys.path.insert(0,D);os.environ.setdefault('WIDTH_SOLVER',D+'/width')
import numpy as np;from rank_one import design;from relaxed import relaxed
dn,n,R,lam=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]);b=f'dat/{dn}_{n}';c=np.fromfile(b+'.cdf');n2=c[-1];C=c[:-1];X=np.fromfile(b+'.x',count=R*n).reshape(R,n)
def path(p,P,B,w,G):
    i,j=np.ogrid[:G+1,:G+1];d=p[j]-p[i];h=G*d/np.maximum(j-i,1);z=np.where((j>i)&(j-i<=w),h*d-2*h*(P[j]-P[i]),np.inf);dp=np.full(G+1,np.inf);dp[0]=0;ps=[];vs=[]
    for _ in range(B):a=dp[:,None]+z;ps.append(a.argmin(0));dp=a.min(0);vs.append(dp[-1])
    e=[G]
    for q in ps[:int(np.argmin(vs))+1][::-1]:e.append(q[e[-1]])
    return np.array(e[::-1])
def spline(x):
    M=4096;y=np.histogram(x,bins=M,range=(0,1))[0];t=(np.arange(M)+.5)/M;best=(np.inf,)
    for r in (1,2,3,4,6,8,12,16,24,32,48):
        if r>n**(1/3):break
        S=np.maximum(0,1-abs(t[:,None]*r-np.arange(r+1)));I=np.linalg.inv(S.T@S/M);s=S.T@y;a=I@s/n;nb=a@s/n;cv=nb-2*(n*n*nb-y@((S@I)*S).sum(1))/(n*(n-1))
        if cv<best[0]:best=(cv,np.r_[0,np.cumsum(S@a)/M])
    return best[1]
o=[]
for x in X:
    k,kk,d,B,K=design(x,lam);G=len(k);p=np.r_[0,np.cumsum(k)]/n;F=C[::65536//G];q=G//min(kk,2**(min(B,K).bit_length()-1)//2);bb=2**(min(B,K).bit_length()-1);w=min(3*q//4,max((G+bb-1)//bb,int(1.5*G/d)))
    L=lambda e:n**(2/3)*(n2+((np.diff(p[e])**2)*G/np.diff(e)).sum()-2*(np.diff(p[e])*np.diff(F[e])*G/np.diff(e)).sum())
    P=spline(x)[::4096//G];o.append([L(path(p,F,B,w,G)),L(relaxed(k,kk,d,B,K)[0]),L(path(p,P,B,w,G)),L(path(p,P,B,G,G)),q and w/q])
o=np.array(o);m=o.mean(0);s=lambda j:(o[:,j]-o[:,1]).std()/len(o)**.5
print(f"{dn:12s} G={G} B={B} menu best {m[0]:.2f} | own trend {m[1]:.2f} | spline, same menu {m[2]:.2f} (diff se {s(2):.2f}) | spline, no width cap {m[3]:.2f} | mean width/block {m[4]:.2f}")
