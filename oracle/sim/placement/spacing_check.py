"""Numerical check of the proof in oracle/notes/equal-spacing.md, sections 1 to 3.
python3 spacing_check.py > spacing_check.txt"""
import numpy as np, sys, time
from math import erfc
from spacing import Grid,interp,F_only,Q,S2
gamma=0.5825971579390106   # -zeta(1/2)/sqrt(2 pi)
tail=lambda z: .5*np.array([erfc(v/np.sqrt(2)) for v in z])
def D(g):
    """Limit loss of a periodic pattern: mean overshoot over 0 at the points, for a start far below."""
    G=Grid(g.min(),1,L=14*np.sqrt(g.max())+14*np.sqrt(g.mean())); x=G.x
    end=np.zeros(G.N); end[-Q:]=interp(np.array([1.]))[0]        # beyond L the solution is constant
    A=np.eye(G.N); b=np.zeros(G.N)
    for v in g[::-1]:
        s=np.sqrt(v); T=G.K(v)+np.outer(tail((G.L-x)/s),end)
        b=s*np.exp(-x*x/2/v)/S2-x*tail(x/s)+T@b; A=T@A
    u=np.linalg.lstsq(np.eye(G.N)-A,b,rcond=None)[0]; return u[-1]
def EF(g,q):
    """Mean over the starting point of E F(next nu gaps), P(nu>=k)=q^k: integral of the hitting probability h."""
    n=len(g); G=Grid(g.min(),1,L=30*np.sqrt(g.mean()/2/(1-q))); A=np.eye(G.N); b=np.zeros(G.N)
    step=lambda v,b: q*(tail(G.x/np.sqrt(v))+G.K(v)@b)
    for v in g[::-1]: b=step(v,b); A=q*G.K(v)@A
    h=np.linalg.solve(np.eye(G.N)-A,b); s=0
    for v in g[::-1]: h=step(v,h); s+=G.w@h
    return s/n
def bound(g,q=1.):
    """Right side of (6)."""
    gb=g.mean(); l=np.linspace(np.log(1e-3),np.log(60),6000); xi=np.exp(l)/np.sqrt(gb); k=-np.log(q)
    a=np.exp(-xi**2*gb/2-k); br=np.tanh((xi**2*gb/2+k)/2)-np.tanh((xi[:,None]**2*g/2+k)/2).mean(1)
    return ((1+a)**2/(1-a)*br/xi).sum()*(l[1]-l[0])/(2*np.pi)
if __name__=="__main__":
    t0=time.time(); rng=np.random.default_rng(0)
    w=9; e=0
    for _ in range(20000):
        n=rng.integers(1,9); a=rng.random(n)**rng.choice([.1,1,3]); P=np.zeros((n,n))
        for i in range(n): P[i,(i+1)%n]+=a[(i+1)%n]
        C=np.linalg.inv(np.eye(n)-P); s=np.linalg.inv((C+C.T)/2).sum(); a0=np.exp(np.log(a).mean()); w=min(w,n*(1-a0)-s)
    print("Lemma 1, 20000 random cases: least value of n(1-abar) minus the exact supremum: %.1e"%w)
    g=np.array([.3,2,.7]); q=.5
    G=Grid(.3,60); s=np.mean([sum((1-q)*q**m*F_only(np.resize(np.roll(g,-j),m),G) for m in range(1,50)) for j in range(3)])
    print("Generating function by the linear system minus by summation: %.1e"%(EF(g,q)-s))
    print("D(equal)-gamma: %.1e"%(D(np.ones(1))-gamma))
    print("\nPatterns scaled to mean gap 1. gain(q) = E F at equal gaps - mean E F of the pattern, geometric number of steps;\nD = limit loss; low = proved lower bound for the gain, (6)")
    print("%-34s %10s %10s %10s %10s %12s %10s"%("gaps","gain(.5)","low(.5)","gain(.99)","low(.99)","D-gamma","low(1)"))
    pats=[[1,1.02],[1,1.2],[1,3],[1,100],[1,1,1,1,16],[1,2,4,8,4,2],[1,5,1,1,9,2,.1],[1,2,3,4,5,6,7,8]]+[list(np.round(np.exp(rng.normal(size=n)*s),2)) for n,s in((4,.3),(6,1),(9,1.5))]
    for p in pats:
        g=np.array(p,float); g/=g.mean(); r=[]
        for q in (.5,.99): r+=[EF(np.ones(1),q)-EF(g,q),bound(g,q)]
        nm=" ".join("%g"%v for v in p); print("%-34s"%(nm if len(nm)<34 else nm[:30]+"..."),*["%10.6f"%v for v in r],"%12.8f %10.6f"%(D(g)-gamma,bound(g)),flush=True)
    g=np.array([.5,1.5]); d=D(g); print("\nD from finite m, gaps 0.5,1.5: sqrt(2m/pi) - mean F over the two shifts (limit %.6f)"%d)
    for m in (20,80,320):
        G=Grid(.5,m); v=np.sqrt(2*m/np.pi)-np.mean([F_only(np.tile(p,m//2),G) for p in (g,g[::-1])]); print("  m %d  %.6f   times sqrt(m) after subtracting the limit %.4f"%(m,v,(v-d)*m**.5))
    print("seconds %.0f"%(time.time()-t0),file=sys.stderr)
