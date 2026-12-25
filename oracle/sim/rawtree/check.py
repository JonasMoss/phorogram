"""Exact rational tests of Theorems 1 and 1' in notes/raw-trees.md, by the referee (AI agent). About a minute or less."""
# exact rational tests: Thm 1 (random polygons, ties, random stopping) and Thm 1' (EDF, all subsets via DP, f known)
from fractions import Fraction as Q
import random, itertools
random.seed(5)
def gcm(P):
    H=[]
    for p in P:
        while len(H)>1 and (H[-1][1]-H[-2][1])*(p[0]-H[-1][0])>=(p[1]-H[-1][1])*(H[-1][0]-H[-2][0]): H.pop()
        H.append(p)
    return H
def ev(H,x):
    for (a,b),(c,d) in zip(H,H[1:]):
        if a<=x<=c: return b+(d-b)*(x-a)/(c-a)
bad=0;N=0
for rep in range(20000):
    n=random.randint(2,9); P=[(Q(i),Q(random.randint(-3,3))) for i in range(n+1)]
    H=gcm(P); cuts=[]; stops=[]
    def rec(a,c):
        s=(P[c][1]-P[a][1])/(P[c][0]-P[a][0]); D=[P[i][1]-P[a][1]-s*(P[i][0]-P[a][0]) for i in range(a,c+1)]
        m=min(D)
        if m<0 and (rep%2 or random.random()<.7):
            x=a+random.choice([i for i,d in enumerate(D) if d==m]); cuts.append(x); rec(a,x); rec(x,c)
        else: stops.append((a,c,m))
    rec(0,n); N+=1
    if any(ev(H,P[x][0])!=P[x][1] for x in cuts): bad+=1
    for a,c,m in stops:
        L=gcm(P[a:c+1])
        if any(ev(L,P[i][0])!=ev(H,P[i][0]) for i in range(a,c+1)): bad+=1
        if m>=0 and any(ev(H,P[i][0])!=ev([P[a],P[c]],P[i][0]) for i in range(a,c+1)): bad+=1
print("Thm1 polygons",N,"violations",bad)
# Thm 1'. F polynomial primitive; loss of partition minus int f^2 = sum( Fn_i^2/d - 2 Fn_i F_i/d )
def test(F,draw,reps,n,grid):
    worst=Q(0); cnt=0; bins=0; idmax=Q(0)
    for _ in range(reps):
        X=sorted(Q(int(draw()*10**6)+0,10**6) for _ in range(n)); 
        if len(set(X))<n or X[0]<=0 or X[-1]>=1: continue
        # left-limit points for gcm (increasing string)
        V=[(Q(0),Q(0))]+[(x,Q(i,n)) for i,x in enumerate(X)]+[(Q(1),Q(1))]
        H=gcm(V)
        for (a,Ga),(c,Gc) in zip(H,H[1:]):
            l=c-a; pts=[(a,Ga)]
            C=[]
            for i,x in enumerate(X):
                if a<x<c: C+= [(x,Q(i,n)),(x,Q(i+1,n))]
            for j in range(1,grid):
                x=a+l*Q(j,grid); C.append((x,Q(sum(y<=x for y in X),n)))
            C=sorted(set(C)); pts+=C+[(c,Gc)]
            cost=lambda p,q:((q[1]-p[1])**2-2*(q[1]-p[1])*(F(q[0])-F(p[0])))/(q[0]-p[0])
            base=cost(pts[0],pts[-1]); best=[Q(0)]
            for j in range(1,len(pts)):
                best.append(min((best[i]+cost(pts[i],pts[j]) for i in range(j) if pts[i][0]<pts[j][0] and best[i] is not None),default=None))
            bins+=1; g=base-best[-1]
            if g>0: cnt+=1; worst=max(worst,g)
            # identity on a random subdivision
            k=random.randint(0,min(4,len(C))); S=[pts[0]]
            for p in sorted(random.sample(C,k)):
                if p[0]>S[-1][0]: S.append(p)
            S.append(pts[-1]); d=[q[0]-p[0] for p,q in zip(S,S[1:])]
            T=[y-Ga-(Gc-Ga)*(x-a)/l for x,y in S]; u=[F(a)+(F(c)-F(a))*(x-a)/l-F(x) for x,_ in S]
            lhs=sum(cost(p,q) for p,q in zip(S,S[1:]))-base
            m=range(len(d)); r1=sum((T[i+1]-T[i])**2/d[i]+2*(T[i+1]-T[i])*(u[i+1]-u[i])/d[i] for i in m)
            r2=sum((T[i+1]-T[i])**2/d[i] for i in m)+2*sum(T[i]*((u[i]-u[i-1])/d[i-1]-(u[i+1]-u[i])/d[i]) for i in range(1,len(d)))
            idmax=max(idmax,abs(lhs-r1),abs(lhs-r2))
    print("bins",bins,"improvable",cnt,"max gain",float(worst),"identity error",idmax)
U=random.random
print("f=2x n=30");test(lambda x:x*x,lambda:U()**.5,20,30,6)
print("f=3x^2 n=12");test(lambda x:x**3,lambda:U()**(1/3),60,12,8)
print("f=1 (constant)");test(lambda x:x,U,30,12,8)
print("f=6x(1-x) nonmonotone");test(lambda x:3*x*x-2*x**3,lambda:sorted([U(),U(),U()])[1],60,12,8)
print("f=2-2x wrong direction");test(lambda x:2*x-x*x,lambda:1-U()**.5,60,12,8)
