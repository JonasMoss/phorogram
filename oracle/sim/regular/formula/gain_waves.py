from check import *
import check, time
def rep2(name,q,n,lo,hi,reps,cells,cut=2.0):
    a=np.arange(len(q)); A=8*np.pi**2*np.sum(a**4.*q**2); m0=(A*n/6)**(1/3); f2=1+2*np.sum((a*q)**2.)
    ms=np.arange(lo,hi); M=ms/n+np.array([E_alias(q,m) for m in ms]); g=np.sqrt(f2*m0*np.log(m0))/n; ex=(M-M.min())/g
    ts=np.sort(ex); Phi=np.max(np.sqrt(4/3*np.log(np.arange(1,len(ts)+1))/np.log(m0))-ts)
    s=f"{name}: m0={m0:.0f} N(.05)={np.sum(ex<=.05)} N(.3)={np.sum(ex<=.3)} N(1)={np.sum(ex<=1)} N(2)={np.sum(ex<=2)} Phi={Phi:.3f}"
    sig=np.sqrt(2*ms*f2/3)/n
    s+=f" model={np.mean([-(ex*g+sig*rng.standard_normal(len(ms))).min()/g for _ in range(1000)]):.3f}"
    if reps:
        k=ex<=cut; mk=ms[k]; ek=ex[k]; p=np.zeros(cells//2+1,complex); p[:len(q)]=-1j*a*q*np.exp(1j*np.pi*a/cells)
        f=1+np.fft.irfft(p*cells,cells); sd=np.sqrt(f/cells); G=[]; IX=[np.rint(np.arange(m+1)*cells/m).astype(np.int64) for m in mk]
        for _ in range(reps):
            W=np.concatenate([[0],np.cumsum(sd*rng.standard_normal(cells))])
            D=np.array([m*(np.sum(np.diff(W[ix])**2)-1)/n for m,ix in zip(mk,IX)])/g; G.append(-(ek+D-D.mean()).min())
        s+=f" sim={np.mean(G):.3f}({np.std(G)/reps**.5:.3f})"
    print(s,f"[{time.time()-t0:.0f}s]",flush=True)
t0=time.time(); N=int(sys.argv[1]); reps=int(sys.argv[2])
e0=.08; c=.08; off=float(sys.argv[3])
for i,K in enumerate(map(int,sys.argv[4:])):
    Q=max(2,2*(K//10)); q,ql,n,h=build(N,K,Q,c,off,3,e0); a=np.arange(len(q))
    print("K",K,"Q",Q,"A_high/A_low",np.sum(a**4.*(q-ql)**2)/np.sum(a**4.*ql**2),"off/gamma",off/N**2/(np.sqrt(N*np.log(N))/n),"resid",[f"{x:.1e}" for x in h])
    w=max(3*K,int(N*.12))
    if i==0: rep2("  no waves",ql,n,N-w,N+w,reps,2**20)
    rep2("  waves",q,n,N-w,N+w,reps,2**20)
