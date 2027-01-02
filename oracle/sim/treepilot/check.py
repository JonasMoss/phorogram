"""By an AI agent. The mixture of practical-first-estimate.md computed a second time, directly from the definition: every tree is listed, integrals by the midpoint rule with many points. Weights over all trees, and the best tree."""
import math,random,subprocess,sys
import numpy as np
from itertools import product
AL=.9
def prior_nodes(tau,m=20001):
    e=np.linspace(-1,1,m+1);G=lambda x:np.sign(x)*(1-1/(1+np.log1p(np.abs(x)/tau)));c=G(e);w=np.diff(c)/(c[-1]-c[0]);return (e[1:]+e[:-1])/2,w
def run(cnt,J,off,ps,weights):
    n=sum(cnt)+ps;cnt=[x+ps/len(cnt) for x in cnt];M=1<<J;L=J+1
    def eff(l,i):w=1<<(L-l);return max(i*w,off),min((i+1)*w,off+M)
    c=lambda a,b:sum(cnt[a-off:b-off]) if b>a else 0
    # returns list over trees of (weight, mean mass profile on the cells relative to mass one on the node)
    def trees(l,i):
        a,b=eff(l,i)
        if b<=a:return [(1.,np.zeros(0))]
        k=c(a,b);w=b-a
        if l==L:return [(1.,np.ones(1))]
        a1,b1=eff(l+1,2*i);a2,b2=eff(l+1,2*i+1)
        if b1<=a1:return trees(l+1,2*i+1)
        if b2<=a2:return trees(l+1,2*i)
        if w==1:return [(1.,np.ones(1))]
        flat=np.ones(w)/w;out=[];pc=.25
        t,p=prior_nodes((n*w/M+1)**-.5)
        if w>=4:
            full=w==1<<(L-l)
            d=min(5,L-l);U=[];K=[];st=1<<(L-l-d);
            for j in range(1<<d):
                x,y=max(a,(i<<(L-l))+j*st),min(b,(i<<(L-l))+(j+1)*st)
                if y>x:U.append((x+y-a-b)/w);K.append(c(x,y))
            lk=np.ones_like(t)
            for u,kk in zip(U,K):lk=lk*(1+t*u)**(AL*kk)
            z=(p*lk).sum();th=(p*lk*t).sum()/z;x=(2*(np.arange(w)+.5)/w-1);out.append((.25*z,flat*(1+th*x)))
        out.append((pc,flat))
        r1=(b1-a1)/w;r2=1-r1;k1,k2=c(a1,b1),c(a2,b2);g=max(r1,r2)
        s=r1*(1+t*r2/g);lk=(s/r1)**(AL*k1)*((1-s)/r2)**(AL*k2);z=(p*lk).sum();m=(p*lk*s).sum()
        if w<1<<(L-l):
            s=(np.arange(40000)+.5)/40000;q=np.where(s<r1,r2/r1,r1/r2)/40000;lk=(s/r1)**(AL*k1)*((1-s)/r2)**(AL*k2);z=(z+(q*lk).sum())/2;m=(m+(q*lk*s).sum())/2
        m/=z
        for (x,P),(y,Q) in product(trees(l+1,2*i),trees(l+1,2*i+1)):out.append((.5*z*x*y,np.concatenate([m*P,(1-m)*Q])))
        return out
    T=trees(0,0)
    if not weights:T=[max(T,key=lambda z:z[0])]
    W=sum(x for x,_ in T);return sum(x*P for x,P in T)/W*M,len(T)
random.seed(3);worst=0
for J,S,ps in((3,1,0),(3,3,0),(3,3,4.5),(3,5,.7)):
    M=1<<J;cnt=[random.choice([0,1,2,5,9]) for _ in range(M)];cnt[5]=30
    for weights in(1,0):
        r=np.zeros(M)
        for s in range(S):q,N=run(cnt,J,int((s*.6180339887498949)%1*M),ps,weights);r+=q/S
        o=np.array([float(x) for x in subprocess.run([sys.argv[1],str(J),str(S),str(ps),str(weights)],input=' '.join(map(str,cnt)),capture_output=True,text=True).stdout.split()])
        print('cells',M,'shifts',S,'pseudo-counts',ps,'mean over trees' if weights else 'best tree','counts',cnt);print('  list of trees',r.round(4));print('  recursion    ',o.round(4));worst=max(worst,abs(o/r-1).max())
print('largest relative difference %.4f'%worst)
