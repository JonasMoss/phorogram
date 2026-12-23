# risk of the best histogram for f with knots in a grid, by placement. usage: rule.py density n samples
import numpy as np,sys,math
nm,n,R=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);T=n**(1/3);C=.2192;rng=np.random.default_rng(5)
erf=np.vectorize(math.erf);Phi=lambda x:.5*(1+erf(x/2**.5));phi=lambda x:np.exp(-x*x/2)/(2*np.pi)**.5
def mix(x): return .6*phi(x+1.5)+.4*phi((x-1.5)/.4)/.4
D={'normal':(phi,lambda x:-x*phi(x),lambda:rng.normal(size=n)),
 'laplace':(lambda x:np.exp(-abs(x))/2,lambda x:-np.sign(x)*np.exp(-abs(x))/2,lambda:rng.laplace(size=n)),
 't3':(lambda x:2/(np.pi*3**.5)*(1+x*x/3)**-2,lambda x:-8*x/(3*np.pi*3**.5)*(1+x*x/3)**-3,lambda:rng.standard_t(3,size=n)),
 'mixture':(mix,lambda x:-.6*(x+1.5)*phi(x+1.5)-.4*(x-1.5)/.4**3*phi((x-1.5)/.4),lambda:np.where(rng.random(n)<.6,rng.normal(-1.5,1,n),rng.normal(1.5,.4,n)))}
f,df,draw=D[nm]
s=np.linspace(-1,1,400001);z=np.sinh(9*s)/np.sinh(9)*3000 if nm=='t3' else 40*s
def cum(y): return np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2*np.diff(z))])
F=cum(f(z));F2=cum(f(z)**2);I=cum((f(z)*abs(df(z)))**(2/3))[-1];rho=f(z)**(1/3)*abs(df(z))**(2/3);J=cum(rho)[-1];Rh=cum(.9*rho/J+.1*f(z));lim=C*I*n**(-2/3)
def loss(K,X):
    K=np.unique(K);m=len(K);N=np.searchsorted(X,K)/n;G=np.interp(K,z,F);V=np.zeros(m)
    for j in range(1,m):
        w=K[j]-K[:j];H=(N[j]-N[:j])/w;V[j]=np.min(V[:j]+H*(H*w-2*(G[j]-G[:j])))
    return F2[-1]+V[-1]
def score(X):  # |g'/g|^(2/3) at the sample, Gaussian kernel, normal reference bandwidth for the derivative
    q=np.quantile(X,[.25,.75]);sd=min(X.std(),(q[1]-q[0])/1.349);h=sd*(4/(5*n))**(1/7)
    lo,hi=X[0]-5*h,X[-1]+5*h;M=min(2**20,int(2**np.ceil(np.log2((hi-lo)/h*24))));d=(hi-lo)/M
    c=np.histogram(X,M,(lo,hi))[0]/n/d;t=np.arange(-6*h,6*h+d/2,d);t=t-t.mean();k=np.exp(-t*t/2/h/h)/(h*(2*np.pi)**.5)*d
    L=2*M if 2*M>M+len(k) else 4*M;fc=np.fft.rfft(c,L);o=(len(k)-1)//2
    g=np.fft.irfft(fc*np.fft.rfft(k,L),L)[o:o+M];g1=np.fft.irfft(fc*np.fft.rfft(-t/h/h*k,L),L)[o:o+M]
    y=lo+(np.arange(M)+.5)*d;return np.abs(np.interp(X,y,g1)/np.maximum(np.interp(X,y,g),1e-300))**(2/3)
out={}
for _ in range(R):
    X=np.sort(draw());w=score(X);w=.9*w/w.mean()+.1;W=(np.cumsum(w)-w/2)/w.sum();lo,hi=X[0]-1e-9,X[-1]+1e-9
    for lam in (5,20):
        G=int(round(lam*T));u=np.arange(1,G)/G
        E=lambda k:np.concatenate([[lo],np.clip(k,lo,hi),[hi]])
        for a,k in (('uniform',lo+(hi-lo)*u),('quantiles',np.quantile(X,u)),('true quantiles',np.interp(u,F/F[-1],z)),('score, true f',np.interp(u,Rh/Rh[-1],z)),('score, estimated',np.interp(u,W,X))):
            out.setdefault((lam,a),[]).append(loss(E(k),X)/lim)
for (lam,a),v in out.items(): print(f'{nm:8s} n={n:6d} G/T={lam:2d} {a:17s} {np.mean(v):.3f} +- {np.std(v)/len(v)**.5:.3f}')
