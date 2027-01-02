from analyze import *
import glob
# E(r) curves at mesh limit: nested 256,128 per price, drop extrapolated with exponent 1/2 (alternative 0.7)
# level taken from R=64 with 160 seeds (control variates), plus paired drop 64->256.
def hermite(x,y,sl,t):
    i=np.searchsorted(x,t)-1;h=x[i+1]-x[i];u=(t-x[i])/h
    return (1+2*u)*(1-u)**2*y[i]+u*(1-u)**2*h*sl[i]+u*u*(3-2*u)*y[i+1]+u*u*(u-1)*h*sl[i+1]
B={1:1/12,2:1/720,3:1/100800}
def curve(s,p=.5,out=False):
    d=load(f'd{s}_price.txt');cv=cvs('cv64.txt');e=load(f'e{s}_price.txt');rows=[]
    fac=1/(2**p-1)
    for pr in sorted({k[1] for k in e}&{k[1] for k in d}):
        q=e;S=sorted(q[(256.,pr)])
        res=[]
        for col in(0,1):
            y=[q[(256.,pr)][x][col]*(1+fac)-q[(128.,pr)][x][col]*fac-q[(64.,pr)][x][col] for x in S];a=est(y);b=at(d,(64.,pr),cv,s,col)
            res+= [a[0]+b[0],np.hypot(a[1],b[1])]
        rows.append([pr,*res])
    return np.array(rows)
if __name__=="__main__":
    for s in(1,2,3):
        A,A7=curve(s),curve(s,.7);print('s',s,'price cells se loss se | loss with p=.7 | fixed loss at same number of cells')
        for a,b in zip(A,A7): print('  %-6g %.4f %.4f  %.4f %.4f | %.4f | %.4f'%(*a,b[3],B[s]/a[1]**(2*s)+s*a[1]))
        o=np.argsort(A[:,1]);x,y,sl=A[o,1],A[o,3],-A[o,0]
        rr={1:[.39,.53,.76,1,1.33,1.7,2.2],2:[.25,.3,.35,.4,.45,.5,.55],3:[.19,.21,.23,.25,.27,.29]}[s]
        print('  E:',' '.join(f'{r}:{hermite(x,y,sl,r):.4f}' for r in rr if x[0]<r<x[-1]))
    for s in(1,2,3):
        d=load(f'd{s}_grid.txt');R=sorted(r for r,p in d if p==0);S=sorted(d[(R[0],0.)])
        def f(S,lo=16):
            x=[];y=[]
            for r in R:
                if lo<=r and 2*r in R:x.append(np.log2(r));y.append(np.log2(np.mean([d[(r,0.)][k][1]-d[(2*r,0.)][k][1] for k in S])))
            return -np.polyfit(x,y,1)[0]
        for lo in(8,16,32,64):
            p=f(S,lo);j=[f([k for k in S if k!=q],lo) for q in S];print('s',s,f'exponent from r>={lo}: {p:.3f} ({np.sqrt((len(S)-1)/len(S)*sum((np.array(j)-np.mean(j))**2)):.3f})')
        # C_s
        top=R[-1];cv=cvs('cv64.txt');b=at(load(f'd{s}_price.txt'),(64.,0.),cv,s,1)
        for p in(.5,.6,.7):
            g=1/(2**p-1);y=[d[(top,0.)][k][1]-d[(64.,0.)][k][1]-g*(d[(top/2,0.)][k][1]-d[(top,0.)][k][1]) for k in S];e=est(y);print(f'  C_{s} tail p={p}: {b[0]+e[0]:.4f} ({np.hypot(b[1],e[1]):.4f})   without tail {b[0]+diff(d,(top,0.),(64.,0.))[0]:.4f}')
    if os.path.exists('t_disc.txt'):
        t={}
        for l in open('t_disc.txt'):
            x=l.split();t.setdefault((int(x[0]),float(x[2])),{})[int(x[3])]=(float(x[6]),float(x[5]))
        for s in(1,2,3):
            for T in(25.,50.):
                if (s,T) in t and os.path.exists(f'cvT{int(T)}.txt'):
                    cv=cvs(f'cvT{int(T)}.txt');q=t[(s,T)];S=[k for k in sorted(q) if k in cv];e=est([q[k][0] for k in S],np.array([cv[k][SUB[s]] for k in S]))
                    print('T',T,'s',s,'loss %.4f (%.4f)'%e,'cells %.4f'%np.mean([q[k][1] for k in S]))
