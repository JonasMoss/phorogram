import numpy as np
rng=np.random.default_rng(1)
# end to end: true multinomial counts, rules from raw definitions; corr of (rule - mean rule) with (loss - mean loss), window-centred
F=lambda x:np.where(x<.5,.4*x+1.2*x*x,1-(.4*(1-x)+1.2*(1-x)**2))
A=5.76;m0=100;n=int(6*m0**3/A);nf=.16+2*.4*.6+5.76/12;r=0
x=(np.arange(400000)+.5)/4e5;fx=.4+2.4*np.minimum(x,1-x);nf=np.mean(fx**2);r=np.mean(A*fx)/A/nf
ms=np.arange(m0-33,m0+34,3)
E=np.unique(np.concatenate([np.round(np.arange(2*m+1)/(2*m),12) for m in ms]))
p=np.diff(F(E));p/=p.sum();mid=(E[1:]+E[:-1])/2
R=4000;out={k:np.zeros((R,len(ms))) for k in('L','lscv','bcv','dbl','enG')}
cell={M:np.minimum((mid*M).astype(int),M-1) for m in ms for M in(m,2*m)}
C=rng.multinomial(n,p,size=R).astype(float)
for a,m in enumerate(ms):
    def cnt(M):
        idx=np.r_[0,np.flatnonzero(np.diff(cell[M]))+1];return np.add.reduceat(C,idx,axis=1)
    N=cnt(m);N2=cnt(2*m);P=np.diff(F(np.arange(m+1)/m))
    S=(N**2).sum(1)*m/n**2;T2=(N2**2).sum(1)*2*m/n**2;Q=(np.diff(N,axis=1)**2).sum(1)*m/n**2
    out['L'][:,a]=((N/n-P)**2).sum(1)*m
    out['lscv'][:,a]=2*m/(n-1)-(n+1)/(n-1)*S
    out['bcv'][:,a]=5*m/(6*n)+Q/12
    out['dbl'][:,a]=T2-S-m/(4*n)
    out['enG'][:,a]=S+(Q/2-m/n)/3
c=lambda Z:(Z-Z.mean(0))-(Z-Z.mean(0)).mean(1)[:,None]
D=c(out['L'])
M=m0/n;
for k,t in(('lscv',-(1+3*r)**-.5),('bcv',3/10**.5),('dbl',-(1/6)/np.sqrt((2/3+.75*r)/3)),('enG',9/np.sqrt(82+108*r))):
    Z=c(out[k]);mu=out[k].mean(0);Mo=ms/n+A/12/ms**2
    al=np.polyfit(Mo,mu,1)[0]
    print(k,'corr %.3f theory %.3f  alpha(fit) %.3f'%((Z*D).mean()/np.sqrt((Z*Z).mean()*(D*D).mean()),t,al))
