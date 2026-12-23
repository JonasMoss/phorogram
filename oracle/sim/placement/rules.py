# Section 7 of notes/score-knots.md: five placements, two of them with weights from a cross-validated spline of the same sample.
# Density: normal, mean 1/2, sd 0.15, cut to [0,1]. eps=0.1. Exact dynamic program over the knots. python3 rules.py > rules.txt
import numpy as np, sys
import math
class norm:
    pdf=staticmethod(lambda x:np.exp(-np.asarray(x)**2/2)/math.sqrt(2*math.pi))
    cdf=staticmethod(lambda x:.5*(1+np.vectorize(math.erf)(np.asarray(x)/math.sqrt(2))))
from multiprocessing import Pool
sd=.15; Z=norm.cdf(.5/sd)-norm.cdf(-.5/sd)
f=lambda x:norm.pdf((x-.5)/sd)/sd/Z
F=lambda x:(norm.cdf((x-.5)/sd)-norm.cdf(-.5/sd))/Z
fp=lambda x:-(x-.5)/sd**2*f(x)
xx=(np.arange(200000)+.5)/200000; F2=np.sum(f(xx)**2)/len(xx)
from phifun import limit as lim
eps=.1
rho0=f(xx)**(1/3)*np.abs(fp(xx))**(2/3); rho0/=rho0.mean(); rho=(1-eps)*rho0+eps
def quant(cum,x,G): return np.interp(np.arange(1,G)/G,cum,x)
def risk(X,s):
    s=np.unique(np.concatenate([[0],s,[1]])); c=np.searchsorted(X,s)/len(X); c[-1]=1; P=F(s); m=len(s)-1
    V=np.zeros(m+1)
    for j in range(1,m+1):
        w=s[j]-s[:j]; p=c[j]-c[:j]; q=P[j]-P[:j]; V[j]=np.min(V[:j]+(p*p-2*p*q)/w)
    return V[m]+F2
def pilots(X):
    # dyadic linear splines, least cross-validation score: (a) 2 <= J < 2T cells, (b) 1 <= J <= T cells as in Lemma 10
    n=len(X); res=[]; top=int(np.log2(n)/3+1e-9)
    for k in range(0,top+2):
        J=2**k
        i=np.minimum((X*J).astype(int),J-1); t=X*J-i
        h=1/J; M=np.zeros((J+1,J+1)); r=np.arange(J)
        M[r,r]+=h/3; M[r+1,r+1]+=h/3; M[r,r+1]+=h/6; M[r+1,r]+=h/6
        b=np.bincount(i,1-t,J+1)+np.bincount(i+1,t,J+1); Mi=np.linalg.inv(M); g=Mi@b/n
        diag=np.sum(Mi[i,i]*(1-t)**2+2*Mi[i,i+1]*t*(1-t)+Mi[i+1,i+1]*t*t)
        cv=g@M@g-2/(n*(n-1))*(b@Mi@b-diag)
        res.append((cv,J,g))
    return min(res[1:],key=lambda t:t[0])[1:],min(res[:-1],key=lambda t:t[0])[1:]
def one(a):
    n,lam,seed=a; rng=np.random.default_rng(seed); 
    X=[]; 
    while len(X)<n: y=.5+sd*rng.standard_normal(n+1000); X=np.concatenate([X,y[(y>0)&(y<1)]])
    X=np.sort(X[:n]); G=round(lam*n**(1/3)); out=[]
    out.append(risk(X,np.arange(1,G)/G))
    out.append(risk(X,quant(np.cumsum(rho)/len(xx),xx,G)))
    def insample(w):
        w=w/w.sum(); C=np.cumsum(w); 
        # mixture (1-eps) mu + eps Leb; knots at observations or inside flat parts
        lo=(1-eps)*(C-w)+eps*X; hi=(1-eps)*C+eps*X
        cum=np.empty(2*n+2); pos=np.empty(2*n+2); cum[0]=0;pos[0]=0;cum[-1]=1;pos[-1]=1
        cum[1:-1:2]=lo;cum[2:-1:2]=hi;pos[1:-1:2]=X;pos[2:-1:2]=X
        return quant(cum,pos,G)
    out.append(risk(X,insample(np.abs(fp(X)/f(X))**(2/3))))
    for (J,g),cut in zip(pilots(X),(.02,2*n**(-1/6))):
        d=np.diff(g)*J; gx=np.interp(xx,np.arange(J+1)/J,g); r=np.maximum(gx,0)**(1/3)*np.abs(d[np.minimum((xx*J).astype(int),J-1)])**(2/3)
        r=(1-eps)*r/r.mean()+eps if r.max()>0 else np.ones_like(xx)
        out.append(risk(X,quant(np.cumsum(r)/len(xx),xx,G)))
        w=np.abs(d[np.minimum((X*J).astype(int),J-1)]/np.maximum(np.interp(X,np.arange(J+1)/J,g),cut))**(2/3)
        out.append(risk(X,insample(w if w.max()>0 else np.ones(n))))
    return np.array(out)*n**(2/3)
if __name__=='__main__':
    print('columns: uniform | rho_eps | sample quantiles, true weights | pilot (a): smooth rule, weights cut at 0.02 | pilot (b): smooth rule, weights cut at 2T^(-1/2)')
    print('second line: standard errors. third line: mean difference to rho_eps on the same samples. fourth line: its standard error')
    with Pool(4) as p:
        for lam in (2,8):
            print('G/T=%d limits: uniform %.3f, all others %.3f'%(lam,lim(f(xx),fp(xx),np.ones_like(xx),lam),lim(f(xx),fp(xx),rho,lam)),flush=True)
            for n,R in ((10**3,2000),(10**4,2000),(10**5,1000),(10**6,480)):
                A=np.array(p.map(one,[(n,lam,s) for s in range(R)],chunksize=4)); B=A-A[:,1:2]
                print('n=1e%d, %d samples'%(round(np.log10(n)),R)); print(' ',*['%.3f'%v for v in A.mean(0)]); print(' ',*['%.3f'%v for v in A.std(0)/R**.5]); print(' ',*['%.4f'%v for v in B.mean(0)]); print(' ',*['%.4f'%v for v in B.std(0)/R**.5],flush=True)
