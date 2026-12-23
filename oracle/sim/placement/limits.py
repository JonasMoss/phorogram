# Section 7 of notes/score-knots.md, deterministic placements. Density: normal, mean 1/2, sd 0.15, cut to [0,1]. eps=0.1.
# Exact dynamic program on cell counts. 'fixed n': multinomial counts, 'Poisson': Poisson number of observations.
# Second part: 16 shifts of the uniform grid on the same sample, mean loss of shift 0 and mean of the least loss.
import numpy as np, math, sys
from multiprocessing import Pool
from phifun import limit, phi, tail
sd=.15; N=200000; e=np.arange(N+1)/N; x=(e[1:]+e[:-1])/2
cdf=np.vectorize(math.erf)((e-.5)/sd/math.sqrt(2))/2; cdf=(cdf-cdf[0])/(cdf[-1]-cdf[0]); f=np.exp(-((x-.5)/sd)**2/2); f/=f.mean(); fp=-(x-.5)/sd**2*f
F2=np.mean(f*f); r0=f**(1/3)*np.abs(fp)**(2/3); r0/=r0.mean(); rho=.9*r0+.1
def places(name,G):
    if name=='uniform': return np.arange(G+1)/G
    c=np.concatenate([[0],np.cumsum(rho)/N]); return np.interp(np.arange(G+1)/G,c/c[-1],e)
def best(s,P,c): # c: samples x (cells+1), cumulative counts / n
    m=len(s)-1; V=np.zeros((c.shape[0],m+1))
    for j in range(1,m+1):
        w=s[j]-s[:j]; p=c[:,j:j+1]-c[:,:j]; q=P[j]-P[:j]; V[:,j]=np.min(V[:,:j]+(p*p-2*p*q)/w,1)
    return V[:,m]+F2
def job(a):
    name,lam,n,mode,seed,R=a; rng=np.random.default_rng(seed); s=places(name,round(lam*n**(1/3))); P=np.interp(s,e,cdf); d=np.diff(P)
    k=rng.multinomial(n,d,R) if mode=='fixed' else rng.poisson(n*d,(R,len(d)))
    c=np.c_[np.zeros(R),np.cumsum(k,1)]/n
    if mode=='fixed': return best(s,P,c)*n**(2/3)
    # Poisson: the bin height is count/n
    return best(s,P,c)*n**(2/3)
def shifts(a):
    n,seed,R=a; K=16; rng=np.random.default_rng(seed); G=round(2*n**(1/3)); s=np.arange(K*G+1)/(K*G); P=np.interp(s,e,cdf)
    c=np.c_[np.zeros(R),np.cumsum(rng.multinomial(n,np.diff(P),R),1)]/n; L=[]
    for t in range(K):
        i=np.unique(np.r_[0,np.arange(t,K*G+1,K),K*G]); L.append(best(s[i],P[i],c[:,i]))
    L=np.array(L)*n**(2/3); return np.array([L[0],L.min(0),L.max(0)])
def ms(v): return '%.4f (%.4f)'%(v.mean(),v.std()/len(v)**.5)
if __name__=='__main__':
    print('int f^2 = %.4f, tail of phi: %.4f + %.4f r^(-1/2)'%(F2,*tail))
    with Pool(4) as p:
        for lam in (2,8):
            for name in ('uniform','rho_eps'):
                print(f'G/T={lam} {name} limit %.4f'%limit(f,fp,np.ones(N) if name=='uniform' else rho,lam),flush=True)
                for n in (10**3,10**4,10**5,10**6)+((10**7,) if lam==2 else ()):
                    T=n**(1/3); G=lam*T; r=max(20,min(2000,int(4e7/G**2))); tot=40000 if G<400 else 8000
                    out=[np.concatenate(p.map(job,[(name,lam,n,mode,7*i+1,r) for i in range(math.ceil(tot/r))])) for mode in ('fixed','Poisson')]
                    print('  n=1e%d  fixed n %s  + int f^2/T: %.4f  Poisson %s'%(round(math.log10(n)),ms(out[0]),out[0].mean()+F2/T,ms(out[1])),flush=True)
        print('16 shifts of the uniform grid, G/T=2: shift 0, least, largest, (mean - least) sqrt(T)')
        for n in (10**3,10**4,10**5,10**6,10**7):
            T=n**(1/3); r=50 if n<10**7 else 20; o=np.concatenate(p.map(shifts,[(n,i,r) for i in range(80 if n<10**7 else 40)]),1)
            print('  n=1e%d'%round(math.log10(n)),*[ms(v) for v in o],'%.2f'%((o[0]-o[1]).mean()*T**.5),flush=True)
