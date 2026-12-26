import numpy as np,sys
for f in sys.argv[2:]:
    a=np.loadtxt(f,ndmin=2);N=float(sys.argv[1]) if sys.argv[1]!='-' else float(f.split('_')[1]);B=(a.shape[1]-1)//2;S=a[:,:B][:,5:B-5];R=len(S);n=S.shape[1]
    def st(S):
        X=S-S.mean(0).mean();return [ (X[:,:n-l]*X[:,l:]).mean() for l in range(13)]
    c=np.array(st(S))/N
    def V(S,L):
        X=S-S.mean();return ((X**2).mean()+2*sum((X[:,:n-l]*X[:,l:]).mean() for l in range(1,L+1)))/N
    out=[];G=20;idx=np.arange(R)%G
    for L in (4,8,12):
        j=np.array([V(S[idx!=g],L) for g in range(G)]);out.append((V(S,L),np.sqrt((G-1)*j.var())))
    tot=S.sum(1).var(ddof=1)/n/N
    print(f,R,'M/sqrtN %.4f(%.4f)'%(S.mean()/N**.5,S.sum(1).std()/n/R**.5/N**.5),' '.join('V%d %.4f(%.4f)'%(L,*o) for L,o in zip((4,8,12),out)),'tot %.4f(%.4f)'%(tot,tot*(2/R)**.5),'cov',np.round(c[:9],4), 'cost',a[:,-1].mean()/B-N)
