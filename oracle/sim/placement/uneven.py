"""Is equal spacing best? The mean maximum of Brownian motion at given points (line), or of the
Brownian loop (circle). Exact for up to 5 points:
E max = sum_{i<j} d_ij/sqrt(2 pi) P(X_k <= X_i for all k | X_i = X_j).
Orthants of dimension up to 3 have a closed form. See score-knots.md, 2.2."""
import numpy as np, itertools
np.seterr(all="ignore")
def emax(V):   # V variogram matrix E(X_i-X_j)^2
    n=len(V); s=0
    for i,j in itertools.combinations(range(n),2):
        o=[k for k in range(n) if k not in(i,j)]
        A=[(k,) for k in o]
        # C(a,b)=cov(X_a-X_i,X_b-X_i)
        C=lambda a,b:(V[a,i]+V[b,i]-V[a,b])/2
        m=len(o); S=np.array([[C(a,b)-C(a,j)*C(b,j)/V[i,j] for b in o] for a in o]).reshape(m,m)
        if m: r=S/np.sqrt(np.outer(np.diag(S),np.diag(S))); r=np.clip(r,-1,1)
        if m==0:p=1
        elif m==1:p=.5
        elif m==2:p=.25+np.arcsin(r[0,1])/(2*np.pi)
        else:p=1/8+(np.arcsin(r[0,1])+np.arcsin(r[0,2])+np.arcsin(r[1,2]))/(4*np.pi)
        s+=np.sqrt(V[i,j])/np.sqrt(2*np.pi)*p
    return s
def line(g): t=np.r_[0,np.cumsum(g)]; return emax(np.abs(t[:,None]-t))
def circ(g): t=np.r_[0,np.cumsum(g[:-1])]; d=np.abs(t[:,None]-t); return emax(d*(1-d))
rng=np.random.default_rng(1)
print('Spitzer check',line(np.ones(4)),sum(np.sqrt(k)/k for k in range(1,5))/np.sqrt(2*np.pi))
for n in (3,4,5):
    e=circ(np.ones(n)/n); b=max(circ(rng.dirichlet(np.ones(n)*a)) for a in (.5,1,5,50,1000) for _ in range(1500))
    print('circle n',n,'equal',e,'best random',b)
for n in (2,3,4):   # concavity of the line version in the gaps, along chords
    w=1e9
    for _ in range(8000):
        a,b=rng.dirichlet(np.ones(n)*rng.choice([.3,1,5]),2)*rng.uniform(.2,2,(2,1)); w=np.fmin(w,line((a+b)/2)-(line(a)+line(b))/2)
    print('line, gaps',n,'least midpoint concavity',w)
for n in (4,5):
    w=1e9
    for _ in range(8000):
        a,b=rng.dirichlet(np.ones(n)*rng.choice([.3,1,5]),2); w=np.fmin(w,circ((a+b)/2)-(circ(a)+circ(b))/2)
    print('circle',n,'least midpoint concavity',w)
