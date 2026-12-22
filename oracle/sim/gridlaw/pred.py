import math,sys
D=sys.argv[1]
rows=[l.split() for l in open(D+'/curve.txt')][1:]
# u=mesh/ell, ell=(f/(n f'^2))^(1/3); phi(u)*u^(1/5)=ratio
n=1e8; um=lambda G:(n*.04)**(1/3)/G
tab=sorted((um(int(r[2])),float(r[5])) for r in rows)
def ratio(u):
    if u<=tab[0][0]: return tab[0][1]
    if u>=tab[-1][0]: return min(tab[-1][1]*(tab[-1][0]/u)**.8,u**-.8)
    for (a,x),(b,y) in zip(tab,tab[1:]):
        if u<=b: w=math.log(u/a)/math.log(b/a); return x+(y-x)*w
def pred(f,d,n,G,lo=0,hi=1,K=20000):
    s=0;h=(hi-lo)/K
    for i in range(K):
        x=lo+(i+.5)*h;fx=f(x);dx=abs(d(x))
        if dx<1e-12: continue
        ell=(fx/(n*dx*dx))**(1/3);u=1/(G*ell)
        s+=min(ratio(u)*u**-.2/ell,n*fx)*h
    return s
P=2*math.pi
S={'1/2+x':(lambda x:.5+x,lambda x:1),'2x':(lambda x:2*x,lambda x:2),'3x^2':(lambda x:3*x*x,lambda x:6*x),
'cos2':(lambda x:1+.9*math.cos(P*x),lambda x:.9*P*math.sin(P*x)),'cos6':(lambda x:1+.9*math.cos(3*P*x),lambda x:2.7*P*math.sin(3*P*x))}
for k,(f,d) in S.items():
    print(k,[(n,G,round(pred(f,d,n,G),1)) for n,G in ((1e4,186),(1e6,200),(1e6,1265),(1e6,3200),(1e8,8618))])
phi=lambda x:math.exp(-x*x/2)/math.sqrt(P)
for n in (256,1024,4096,16384,65536,262144,1e6):
    M=math.ceil(2*n**(1/12));k=math.ceil(4*n**(5/12)); m=pred(phi,lambda x:x*phi(x),n,k,-M,M)
    print('normal',n,round(m,1),'ratio',round(m/n**(1/3),2))
