import numpy as np
# f(x)=1/2+x on [0,1]
f=lambda x:.5+x; F=lambda x:(x+x*x)/2; Q=lambda u:(-1+np.sqrt(1+8*u))/2; F2=lambda a,b:((.5+b)**3-(.5+a)**3)/3
TB=np.array([0,.1,.5,1,1.5,2,2.5,3,3.4]);BB=np.array([0,.03,.12,.33,.69,1.17,1.71,2.37,9])
def loss(K,X):
    K=np.asarray(K);n=len(X);N=np.diff(np.searchsorted(X,K));w=np.diff(K);H=N/n/w
    return (H*H*w-2*H*np.diff(F(K))+F2(K[:-1],K[1:])).sum()
def pre(n):  # local length (6 f/n)^(1/3): equal steps in the integral of its inverse, 1/(6^(1/3)) n^(1/3) f^(-1/3)
    g=lambda x:(n/6)**(1/3)*1.5*(f(x)**(2/3)-.5**(2/3));m=max(1,round(g(1.)));y=np.arange(m+1)/m*g(1.)
    return (y/((n/6)**(1/3)*1.5)+.5**(2/3))**1.5-.5
def online(X):
    n=len(X);K=[0.];a=0.;i0=0
    grid=np.unique(np.concatenate([np.linspace(0,1,40*n+1)[1:],X]))   # fine sweep
    cnt=np.searchsorted(X,grid);j=0
    while a<1-1e-9:
        l=(f(a)/n)**(1/3);b=min(1.,a+3.4*l);e=np.searchsorted(grid,b,side='right');x=grid[j:e]
        if len(x)==0:break
        m=n*(F(x)-F(a));D=cnt[j:e]-i0-m;t=(x-a)/l;th=np.interp(t,TB,BB)
        cross=np.zeros(len(x),bool);cross[1:]=(D[:-1]>0)&(D[1:]<=0)      # count = expectation, passed from above
        s=np.nonzero(cross|(D*D<=m*th*th))[0];k=s[0] if len(s) else len(x)-1
        a=x[k];j+=k+1;i0=cnt[j-1];K.append(a)
    K[-1]=1.;return np.array(K)
def oracle(X):
    n=len(X);t=[0.];N=[0];p=0.
    for i in range(n+1):
        q=X[i] if i<n else 1.;t+=[(p+q)/2,q];N+=[i,i]
        if i<n:t.append(q);N.append(i+1)
        p=q
    t=np.array(t);N=np.array(N);G=F(t);m=len(t);V=np.full(m,1e18);V[0]=0;P=np.zeros(m,int)
    for j in range(1,m):
        w=t[j]-t[:j];dn=(N[j]-N[:j])/n;ok=w>1e-13;c=np.full(j,1e18);H=dn[ok]/w[ok];c[ok]=V[:j][ok]+H*(H*w[ok]-2*(G[j]-G[:j][ok]));z=(~ok)&(dn==0);c[z]=V[:j][z];P[j]=np.argmin(c);V[j]=c[P[j]]
    K=[m-1];
    while K[-1]>0:K.append(P[K[-1]])
    K=np.unique(np.round(t[K[::-1]],12));return K,V[-1]+F2(0,1)
if __name__=='__main__':
    import sys
    n,R=int(sys.argv[1]),int(sys.argv[2]);rng=np.random.default_rng(n);I=(1.5**(5/3)-.5**(5/3))*.6;A=[]
    for _ in range(R):
        X=np.sort(Q(rng.random(n)));Ko,lo=oracle(X);Kp=pre(n);Ks=online(X)
        occ=lambda K:(np.diff(np.searchsorted(X,K))>0).sum()
        A.append([loss(Kp,X),loss(Ks,X),lo,occ(Kp),occ(Ks),occ(Ko)])
    A=np.array(A);m=A.mean(0);se=A.std(0)/R**.5
    print(n,'loss/(I n^-2/3) pre,seq,oracle:',np.round(m[:3]*n**(2/3)/I,3),'+-',np.round(se[:3]*n**(2/3)/I,3),'bins',np.round(m[3:],1))
