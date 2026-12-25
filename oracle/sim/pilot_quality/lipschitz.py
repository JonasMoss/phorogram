# Theorem 3 of implied-pilots.md on 16 cells, T=4, e=sin(1.6t), and its lemma at ties found by bisection.
import numpy as np
rng=np.random.default_rng(5);T=4.;G=16;t=np.linspace(0,T,G+1);d=T/G
def best(Y,Gp):
    O=[0.];p=[0]
    for j in range(1,G+1):
        i=np.arange(j);l=(j-i)*d;y=Y[j]-Y[i];g=Gp[j]-Gp[i];c=np.array(O)+((y-g)**2-g**2)/l;k=int(c.argmin());O.append(c[k]);p.append(k)
    K=[G]
    while K[-1]:K.append(p[K[-1]])
    return O[-1],K[::-1]
f=np.linspace(0,T,4001)
def U(K,Y,Gf):return np.interp(f,t[K],Y[K])-Gf
def ip(a,b):return np.trapezoid(a*b,f) if hasattr(np,'trapezoid') else np.trapz(a*b,f)
w=1.6;e=np.sin(w*f);E=lambda x:(1-np.cos(w*x))/w;lam=w*np.cos(w*f)
A=[0,.05,.1,.2,.4,.8];R=4000;m=np.zeros((R,len(A)));s=np.zeros((R,len(A)))
for r in range(R):
    Y=t**2/2+np.concatenate([[0],np.cumsum(rng.normal(size=G))*np.sqrt(d)])
    for k,a in enumerate(A):
        o,K=best(Y,t**2/2+a*E(t));m[r,k]=-ip(U(K,Y,f**2/2),lam)
        H=np.gradient(U(K,Y,f**2/2+a*E(f)),f);s[r,k]=np.sqrt(ip(H,H))
sig2=(s**2).mean(0).max();L=8/9*ip(lam,lam)*T*T*(1+np.sqrt(sig2));M=m.mean(0);print('Lambda',L,'sigma2',sig2)
for k in range(1,len(A)):print(A[k],'slope of m',(M[k]-M[0])/A[k],'se',(m[:,k]-m[:,0]).std()/A[k]/R**.5)
# lemma: locate ties by bisection in a
mx=0;n=0
for r in range(600):
    Y=t**2/2+np.concatenate([[0],np.cumsum(rng.normal(size=G))*np.sqrt(d)])
    lo,hi=-1.5,1.5;P=lambda a:best(Y,t**2/2+a*E(t))[1]
    k0,k1=P(lo),P(hi)
    if k0==k1:continue
    for _ in range(45):
        mid=(lo+hi)/2;k=P(mid)
        if k==k0:lo=mid
        else:hi=mid;k1=k
    a=lo;Gf=f**2/2+a*E(f);Gt=t**2/2+a*E(t);Z=Y-Gt
    dU=U(k0,Y,Gf)-U(k1,Y,Gf);dC=np.interp(f,t[k0],Z[k0])-np.interp(f,t[k1],Z[k1]);q=ip(dU,dU)/ip(dC,dC);mx=max(mx,q);n+=1
print('ties',n,'max ratio',mx,'bound',16/3)
