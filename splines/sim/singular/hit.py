"""Mean loss with equal knots when f has a jump or a kink at x0, f known, smoothest splines of order s.
'best' is the best number of cells. 'typical' is the least, over m, of the mean loss averaged over m..1.25m cells,
so it does not profit from a knot that happens to fall on x0. C_fix R^(1/(2s+1)) uses f^(s) away from x0.
Usage: python3 hit.py   (numpy only, under a minute)"""
import numpy as np
from math import factorial
GX,GW=np.polynomial.legendre.leggauss(12);GX=(GX+1)/2;GW=GW/2
B={1:1/12,2:1/720,3:1/30240}
def parts(s,f,x0,m):
    t=np.linspace(0,1,m+1);a=t[:-1];b=t[1:]          # split the cell that contains x0
    j=min(int(x0*m),m-1);c=x0
    lo=np.r_[a,c];hi=np.r_[b,b[j]];hi[j]=c;cell=np.r_[np.arange(m),j]
    keep=hi-lo>1e-14;lo,hi,cell=lo[keep],hi[keep],cell[keep]
    x=lo[:,None]+GX*(hi-lo)[:,None];w=GW*(hi-lo)[:,None];F=f(x)
    T=np.r_[np.zeros(s-1),t,np.ones(s-1)];i=cell[:,None]+s-1
    N=[np.ones_like(x)]
    for k in range(1,s):
        new=[0]*(k+1)
        for r in range(k):
            l,h=T[i+r+1-k],T[i+r+1];z=N[r]/(h-l);new[r]=new[r]+(h-x)*z;new[r+1]=new[r+1]+(x-l)*z
        N=new
    d=m+s-1;G=np.zeros((d,d));M=np.zeros((d,d));v=np.zeros(d)
    for p in range(s):
        np.add.at(v,cell+p,(w*F*N[p]).sum(1))
        for r in range(s):
            np.add.at(G,(cell+p,cell+r),(w*N[p]*N[r]).sum(1));np.add.at(M,(cell+p,cell+r),(w*F*N[p]*N[r]).sum(1))
    X=np.linalg.solve(G,np.c_[M,v])
    res=sum(X[cell+p,-1][:,None]*N[p] for p in range(s))-F       # residual, so no cancellation
    return (w*res**2).sum(),np.trace(X[:,:-1])-v@X[:,-1]
def dens(kind,x0):
    g={'jump':lambda x:np.exp(-2*x)*(1+.5*(x>x0)),'kink':lambda x:np.exp(-4*abs(x-x0))}[kind]
    x=np.r_[x0*GX,x0+(1-x0)*GX];w=np.r_[x0*GW,(1-x0)*GW]
    c=1/(w*g(x)).sum();return (lambda y:c*g(y)),lambda s:(w*(({'jump':2,'kink':4}[kind]**s)*c*g(x))**2).sum()
gold=(5**.5-1)/2
if __name__=="__main__":
    for kind,s,top in(('jump',1,900),('jump',2,420),('kink',2,260),('kink',3,260)):
        for name,x0 in(('1/2',.5),('1/3',1/3),('golden',gold)):
            f,R=dens(kind,x0);E=np.array([parts(s,f,x0,m) for m in range(1,top+1)]);ms=np.arange(1,top+1)
            C=(2*s+1)/(2*s)*(2*s*B[s]*R(s))**(1/(2*s+1));prev=None;out=[]
            for n in(1e3,1e4,1e5,1e6):
                L=E[:,0]+E[:,1]/n;b=L.min();mb=ms[L.argmin()]
                S=np.r_[0,np.cumsum(L)];q=ms[:int(top/1.25)-1];e=np.ceil(1.25*q).astype(int)
                A=(S[e]-S[q-1])/(e-q+1);ty=A.min();mt=q[A.argmin()]
                ex='' if prev is None else f'  exponents {-np.log10(b/prev[0]):.2f} {-np.log10(ty/prev[1]):.2f}'
                print(f'{kind} s={s} x0={name:6} n={n:.0e} best {b:.2e} (m={mb})  typical {ty:.2e} (m={mt})  best/(C_fix R^..n^-..)={b/(C*n**(-2*s/(2*s+1))):.2f}{ex}');prev=b,ty
