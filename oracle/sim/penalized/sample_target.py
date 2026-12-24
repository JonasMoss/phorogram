"""Same samples and solver as wave.py: own line of each histogram against a line or spline fitted to the sample.
Build width as in README.md, set WIDTH_SOLVER, run python3 sample_target.py (15 seconds)."""
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from relaxed import solve_width
from relax_study import sample
W=4*np.pi
def path(p,P,B,w,G):
    i,j=np.ogrid[:G+1,:G+1];D=p[j]-p[i];h=G*D/np.maximum(j-i,1)
    c=np.where((j>i)&(j-i<=w),h*D-2*h*(P[j]-P[i]),np.inf);dp=np.full(G+1,np.inf);dp[0]=0;ps=[];vs=[]
    for _ in range(B):
        a=dp[:,None]+c;ps.append(a.argmin(0));dp=a.min(0);vs.append(dp[-1])
    cuts=[G]
    for q in ps[:int(np.argmin(vs))+1][::-1]:cuts.append(q[cuts[-1]])
    return np.array(cuts[::-1])
def one(a):
    n,G,B,w,x=a;cnt=np.histogram(x,bins=G,range=(0,1))[0];t=np.arange(G+1)/G;F=t+.8*np.sin(W*t)/W;p=np.r_[0,np.cumsum(cnt)]/n;c=(np.arange(G)+.5)/G;y=cnt*G/n;o=[]
    f1=None
    def ev(cuts,k):
        ww=np.diff(t[cuts]);h=np.diff(p[cuts])/ww;H=np.repeat(h,np.diff(cuts)).reshape(k,-1);z=np.arange(G//k)-(G//k-1)/2
        tr=(np.diff(F)*G).reshape(k,-1)@z;return n**(2/3)*(1.32+h@np.diff(p[cuts]-2*F[cuts])),((H@z)@tr)/(tr@tr)
    for k in (4,8,16):
        q=G//k;b=np.arange(G)//q;z=c*G-b*q-q/2
        A=np.zeros((G,2*k));A[np.arange(G),2*b]=1;A[np.arange(G),2*b+1]=z
        S=np.array([np.maximum(0,1-abs(c*k-j)) for j in range(k+1)]).T
        cu=[np.array(solve_width(cnt,k,B,w)[1])]
        for M in (A,S):cu.append(path(p,np.r_[0,np.cumsum(M@np.linalg.lstsq(M,y,rcond=None)[0])]/G,B,w,G))
        o.append([v for u in cu for v in ev(u,k)])
    return o
if __name__=='__main__':
    rng=np.random.default_rng(3674);jobs=[]
    for n in (1000,4096,32768):
        for r in range(100):
            x=sample(rng,n,True)
            if n==4096:jobs.append((n,64,16,6,x))
            if n==32768:jobs.append((n,128,32,6,x))
    with ProcessPoolExecutor(4) as e:R=np.array(list(e.map(one,jobs)))
    for s,n in ((slice(0,100),4096),(slice(100,200),32768)):
        for i,k in enumerate((4,8,16)):
            r=R[s,i];se=lambda j:(r[:,j]-r[:,0]).std()/10
            print(f"n={n} blocks={k} own line {r[:,0].mean():.3f} (slope {r[:,1].mean():.2f}) | sample's broken line {r[:,2].mean():.3f} (slope {r[:,3].mean():.2f}, diff se {se(2):.3f}) | sample's continuous spline {r[:,4].mean():.3f} (slope {r[:,5].mean():.2f}, diff se {se(4):.3f})")
