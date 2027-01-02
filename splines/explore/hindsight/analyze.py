import numpy as np, os
SUB={1:[0,3,6,1,4,7],2:[3,4,6,7,9,10],3:[6,7,8,9,10,11,13]}
def load(fn,disc=True):
    d={}
    for l in open(fn):
        x=l.split()
        if len(x)!=(12 if disc else 12):continue
        x=list(map(float,x))
        if disc: s,r,T,sd,pr,c,lo,mx=x[:8];extra=x[8:]
        else: r,T,sd,pr,K,c,lo,mx=x[:8];extra=x[8:]
        d.setdefault((r,pr),{})[int(sd)]=(c,lo,mx,*[e*c for e in extra])
    return d
def cvs(fn): return {int(l.split()[2]):np.array(list(map(float,l.split()[3:]))) for l in open(fn)}
def est(y,X=None):
    y=np.asarray(y,float);n=len(y)
    if X is None or n<3*X.shape[1]: return y.mean(),y.std(ddof=1)/np.sqrt(n)
    A=np.c_[np.ones(n),X];b,*_=np.linalg.lstsq(A,y,rcond=None);e=y-A@b
    return b[0],np.sqrt(e@e/(n-A.shape[1])*np.linalg.inv(A.T@A)[0,0])
def at(d,key,cv,s,col):
    q=d[key];S=sorted(k for k in q if cv is None or k in cv)
    return est([q[k][col] for k in S],None if cv is None else np.array([cv[k][SUB[s]] for k in S]))
def diff(d,k1,k2,col=1):
    S=sorted(set(d[k1])&set(d[k2]));return est([d[k1][s][col]-d[k2][s][col] for s in S])
if __name__=="__main__":
    for s in (1,2,3):
        if os.path.exists(f'd{s}_price.txt'):
            d=load(f'd{s}_price.txt');cv=cvs('cv64.txt');print('disc s',s,'R=64, control variates')
            for (r,p) in sorted(d): c,l=at(d,(r,p),cv,s,0),at(d,(r,p),cv,s,1);print(f'  price {p:<6g} cells {c[0]:.4f} ({c[1]:.4f}) loss {l[0]:.5f} ({l[1]:.5f}) raw {at(d,(r,p),None,s,1)}')
        fn=f'd{s}_grid.txt'
        if os.path.exists(fn) and os.path.getsize(fn):
            d=load(fn);R=sorted({k[0] for k in d});pv=None;print(' grid s',s,'n',len(d[(R[0],0)]))
            for r in R:
                o=f'  r {r:<6g} cells p0 {at(d,(r,0.),None,s,0)[0]:.4f} p1e-5 {at(d,(r,1e-5),None,s,0)[0]:.4f} p.03 {at(d,(r,.03),None,s,0)[0]:.4f} loss {at(d,(r,0.),None,s,1)[0]:.5f} <.05 {at(d,(r,0.),None,s,3)[0]:.4f}'
                if 2*r in R:
                    D=diff(d,(r,0.),(2*r,0.));o+=f' drop to 2r {D[0]:.5f} ({D[1]:.5f})'
                    C=diff(d,(2*r,0.),(r,0.),0);o+=f' more cells {C[0]:.4f} ({C[1]:.4f})'
                    if pv:o+=f' local exponent {np.log2(pv/D[0]):.2f}'
                    pv=D[0]
                print(o)
