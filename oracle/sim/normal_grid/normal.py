"""Bins of the oracle and of kernel pilots for standard normal samples on the grid of the paper.
Build: g++ -O3 -march=native -shared -fPIC -fno-trapping-math fit.cpp -o /tmp/fit.so   Run: python3 normal.py /tmp/fit.so n samples seed"""
import numpy as np, ctypes, math, sys, os
def lib(name):
    L=ctypes.CDLL(os.path.abspath(name)); d=np.ctypeslib.ndpointer(float)
    L.fit.restype=ctypes.c_long; L.fit.argtypes=[ctypes.c_long,ctypes.c_double,ctypes.c_double,d,d,ctypes.c_double,np.ctypeslib.ndpointer(np.int64)]; return L
def half(N,q,n,h,dl,L):
    c=max(0,min(np.argmax(N>0),np.searchsorted(np.cumsum(q),1e-4))-1); N=N[c:]; q=q[c:]  # beyond this less than 1e-4 expected
    k=np.zeros(len(N)+1,np.int64); m=L.fit(len(N),n,h,np.ascontiguousarray(N,float),np.ascontiguousarray(q,float),dl,k); return np.r_[0,k[1:m]+c]
def fit(N,q,n,h,dl,L):   # knot at 0 forced
    K=len(N)//2; a=half(N[:K],q[:K],n,h,dl,L); b=half(N[K:][::-1],q[K:][::-1],n,h,dl,L); return np.r_[a,(2*K-b)[::-1][1:]]
def setup(n):
    M=math.ceil(2*n**(1/12)-1e-9); k=math.ceil(4*n**(5/12)-1e-9)
    t=np.array([0.5*math.erfc(i/k/math.sqrt(2)) for i in range(M*k+1)]); p=t[:-1]-t[1:]
    return M,k,np.r_[p[::-1],p]
def kde(N,b,k):
    K=len(N); m=1<<int(math.ceil(math.log2(K+20*b*k+2))); w=np.exp(-2*(np.pi*np.fft.rfftfreq(m)*b*k)**2)
    return np.maximum(np.fft.irfft(np.fft.rfft(N,m)*w,m)[:K],0)
def occ(kn,N):
    c=np.r_[0,np.cumsum(N)]; return np.diff(c[kn])>0

# Lattice function psi of grid-law.md, table in section 9: psi(u^3) = tab(u) u^(4/5).
U=np.log([.011,.031,.0625,.125,.25,.5,1,2,4]); TAB=[.953,.935,.919,.893,.848,.784,.691,.553,.330]
def psi(th): u=np.maximum(th,1e-300)**(1/3); return np.minimum(1,np.interp(np.log(u),U,TAB)*u**.8)
def predict(n):                                  # G int psi(n f'^2/(G^3 f)) over {n f/G >= 1}, and over {n f >= 1}
    k=math.ceil(4*n**(5/12)-1e-9); x=(np.arange(200000)+.5)*1e-4; f=np.exp(-x*x/2)/math.sqrt(2*math.pi)
    y=2e-4*k*psi(n*x*x*f/k**3); return y[n*f>=k].sum(), y[n*f>=1].sum()
if __name__=="__main__":
    L=lib(sys.argv[1]); n=int(float(sys.argv[2])); R=int(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4]))
    M,k,p=setup(n); l=math.log(n); x=(np.arange(len(p))+.5)/k-M; nu=n*np.exp(-x*x/2)/math.sqrt(2*math.pi)/k; out={}
    rules={"oracle":None,"n^-1/5":1.06*n**-.2,"log n":n**(-1/3)*l,"(log n)^5/8":n**(-1/3)*l**.625,"n^-1/3":n**(-1/3)}
    for _ in range(R):
        N=rng.multinomial(n,p/p.sum())
        for r,b in rules.items():
            g=p*n if b is None else kde(N,b,k)
            kn=fit(N,g,n,1/k,1e-6,L); o=occ(kn,N); c=nu[(kn[:-1]+kn[1:])[o]//2]; a=np.abs(x[(kn[:-1]+kn[1:])[o]//2])
            up=occ(fit(N,g,n,1/k,-1e-6,L),N).sum() if n<=1e9 else np.nan
            out.setdefault(r,[]).append((o.sum(),up,(a<=2).mean(),(c>=10).mean(),((c>=1)&(c<10)).mean(),(c<1).mean()))
    P=predict(n)
    for r,v in out.items():
        v=np.array(v); m=v.mean(0); print("%.0e %-12s R=%d m-=%.1f se=%.1f m-/n^.35=%.3f m+/m-=%.3f |x|<=2:%.3f nu>=10:%.3f 1..10:%.3f nu<1:%.3f pred=%.0f %.0f"%(n,r,R,m[0],v[:,0].std(ddof=1)/R**.5,m[0]/n**.35,m[1]/m[0],*m[2:],*P),flush=True)
