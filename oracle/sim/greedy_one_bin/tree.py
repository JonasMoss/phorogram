"""Deterministic greedy tree of f: size of the correction E(x) to the phase, and the multipliers of the first harmonic."""
import numpy as np
def run(name,f,F,df,K=11):
    n=1<<16;x=(np.arange(n)+.5)/n;C=np.concatenate([[0],np.cumsum(np.abs(df(x))**(2/3))/n]);g=np.linspace(0,1,n+1)
    m=lambda a,b:np.interp(b,g,C)-np.interp(a,g,C)
    def cut(a,c):
        G=lambda t:(F(t)-F(a)-(t-a)/(c-a)*(F(c)-F(a)))**2/((t-a)*(c-t))
        t=np.linspace(a,c,2002)[1:-1];i=np.argmax(G(t));l,r=t[max(i-1,0)],t[min(i+1,1999)]
        for _ in range(3):
            s=np.linspace(l,r,201);s=s[(s>a)&(s<c)];i=np.argmax(G(s));l,r=s[max(i-1,0)],s[min(i+1,len(s)-1)]
        return s[i]
    bins=[(0.,1.)];out=[]
    for k in range(1,9):
        new=[];eps=0
        for a,c in bins:
            t=cut(a,c);new+=[(a,t),(t,c)];eps=max(eps,abs(m(a,t)/m(a,c)-.5))
        bins=new;out.append(eps)
    E=np.zeros(n)
    for a,c in bins:E[(x>a)&(x<c)]=np.log2(m(a,c)*2**8/C[-1])
    w=(f(x)*np.abs(df(x)))**(2/3)
    mult=[abs(np.mean(w*np.exp(2j*np.pi*k*(E-np.log2(f(x))/3))))/np.mean(w) for k in(1,2,3)]
    m0=[abs(np.mean(w*np.exp(-2j*np.pi*k*np.log2(f(x))/3)))/np.mean(w) for k in(1,2,3)]
    print(name,'max|share-1/2| per level',' '.join('%.1e'%e for e in out),'| E in [%.4f,%.4f]'%(E.min(),E.max()),'| multipliers',np.round(mult,3),'without E',np.round(m0,3))
e3=np.exp(3)-1
run('linear',lambda x:.5+x,lambda x:.5*x+.5*x*x,lambda x:0*x+1)
run('exp',lambda x:3*np.exp(3*x)/e3,lambda x:np.expm1(3*x)/e3,lambda x:9*np.exp(3*x)/e3)
run('0.5+0.25x+1.125x^2',lambda x:.5+.25*x+1.125*x**2,lambda x:.5*x+.125*x**2+.375*x**3,lambda x:.25+2.25*x)
