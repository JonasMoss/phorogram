# Final tables and plot. Corrections, each from paired or independent runs: mesh limit and the effect of the two ends (a/T).
from analyze import *
from a3 import curve,hermite,B
import json
def edge(s):  # a(price) in loss(T)=loss+a/T, and in cells
    d=load(f'd{s}_price.txt');f=load(f'f{s}_T50.txt');c2=cvs('cv64.txt');c5=cvs('cvT50.txt');o={}
    for pr in sorted({k[1] for k in f}&{k[1] for k in d}):
        r=[]
        for col in(0,1):
            a=at(f,(64.,pr),c5,s,col);b=at(d,(64.,pr),c2,s,col);g=1/50-1/200
            r+=[(a[0]-b[0])/g,np.hypot(a[1],b[1])/g]
        o[pr]=r
    return o
def cont():
    d=load('c_price.txt',False)
    if os.path.exists('c_price2.txt'):
        for k,v in load('c_price2.txt',False).items(): d[k].update(v)
    c=cvs('cv16.txt');t=load('c_T50.txt',False);c5=cvs('cvc50.txt');out=[]
    for k in sorted(d):
        n,l=at(d,k,c,2,0),at(d,k,c,2,1);n5,l5=at(t,k,c5,2,0),at(t,k,c5,2,1);w=1/3 # a/200 = (x50-x200)/3
        out.append([k[1],n[0]-w*(n5[0]-n[0]),np.hypot(4/3*n[1],w*n5[1]),l[0]-w*(l5[0]-l[0]),np.hypot(4/3*l[1],w*l5[1]),l[0],n[0]])
    return np.array(out)
if __name__=="__main__":
    res={}
    for s in(1,2,3):
        A=curve(s);e=edge(s);print('s',s,'price  cells(se)  loss(se)  [end effect a (se)]')
        for a in A:
            x=e[a[0]];a[1]-=x[0]/200;a[3]-=x[2]/200;a[2]=np.hypot(a[2],x[1]/200);a[4]=np.hypot(a[4],x[3]/200)
            print('  %-6g %.4f (%.4f)  %.4f (%.4f)'%tuple(a),'  [%.2f (%.2f)]'%(x[2],x[3]))
        o=np.argsort(A[:,1]);res[s]=A[o]
        rr={1:[.39,.53,.76,1,1.33,1.7,2.2],2:[.25,.28,.31,.35,.4,.45,.5,.55],3:[.19,.21,.23,.25,.27,.29]}[s]
        print('  E:',' '.join(f'{r}:{hermite(A[o,1],A[o,3],-A[o,0],r):.4f}' for r in rr))
    C=cont();print('continuous linear, mesh 1/16, K=40, price knots(se) loss(se), fixed equal knots at the same number')
    for a in C: print('  %-5g %.4f (%.4f)  %.4f (%.4f)   raw %.4f at %.4f'%tuple(a),' fixed %.4f'%(a[1]**-4/720+a[1]))
    o=np.argsort(C[:,1]);res['c']=C[o];print('  E:',' '.join(f'{r}:{hermite(C[o,1],C[o,3],-C[o,0],r):.4f}' for r in(.25,.28,.31,.354,.4,.45,.5)))
    import matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size':11,'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':'#999','text.color':'#191919','axes.labelcolor':'#191919','xtick.color':'#666','ytick.color':'#666'})
    fig,(ax,bx)=plt.subplots(1,2,figsize=(12,5.2),sharey=True);col={1:'#257de0',2:'#f47230','c':'#00b894',3:'#6a4ce2'}
    lab={1:'histogram',2:'linear, with jumps','c':'linear, continuous (upper bound)',3:'quadratic, with jumps'}
    for k in(1,2,3,'c'):
        A=res[k];x=np.geomspace(A[0,1]*1.0001,A[-1,1]*.9999,200);y=[hermite(A[:,1],A[:,3],-A[:,0],t) for t in x]
        ax.plot(x,y,color=col[k],lw=2,label=lab[k]);ax.plot(A[:,1],A[:,3],'o',color=col[k],ms=5,mec='white',mew=.8)
        h=np.geomspace(.15,2,300);f=h**-4/720+h if k=='c' else B[k]*h**(-2.*k)+k*h
        ax.plot(h,f,'--',color=col[k],lw=1.3)
    ax.plot([],[],'--',color='#666',lw=1.3,label='fixed in advance, equal cells')
    ax.set_xscale('log');ax.set_xlim(.17,4);ax.set_ylim(0,1.2);tk=[.2,.3,.5,1,2,4]
    ax.set_xticks(tk,[str(t) for t in tk]);ax.minorticks_off();ax.set_xlabel('knots used per natural length');ax.set_ylabel('loss per natural length')
    ax.set_title('Number limited, places free in hindsight',loc='left',fontsize=11.5);ax.set_ylim(0,1.2)
    for k in(1,2,3,'c'):
        d=load('gc.txt' if k=='c' else f'g{k}.txt',k!='c');ends=C[C[:,0]==0][0][5]-C[C[:,0]==0][0][3] if k=='c' else edge(k)[0.][2]/200
        R=sorted(r for r,p in d);y=[est([v[1] for v in d[(r,0.)].values()])[0]-ends*(r>=1) for r in R]
        er=[est([v[1] for v in d[(r,0.)].values()])[1] for r in R]
        if k=='c': R.append(16.);y.append(C[C[:,0]==0][0][3]);er.append(C[C[:,0]==0][0][4])
        else:  # finer lists: value at 64 from the main runs, paired differences to the others
            g=load(f'd{k}_grid.txt');main=at(load(f'd{k}_price.txt'),(64.,0.),cvs('cv64.txt'),k,1);q=sorted(r for r,p in g if p==0 and r>16)
            for r in q:
                D=diff(g,(r,0.),(64.,0.)) if r!=64 else (0,0);R.append(r);y.append(main[0]+D[0]-ends);er.append(np.hypot(main[1],D[1]))
        print('allowed knots',k,' '.join(f'{r:g}:{v:.3f}({e:.3f})' for r,v,e in zip(R,y,er)))
        bx.plot(R,y,'-o',color=col[k],lw=2,ms=5,mec='white',mew=.8)
        bx.annotate(lab[k].replace(' (upper bound)',''),(R[-1],y[-1]),xytext=(8,0) if k!='c' else (-96,-17),textcoords='offset points',fontsize=9.5,va='center')
    bx.set_xscale('log',base=2);bx.set_xlim(.22,12000);bx.set_xticks([.25,1,4,16,64,256,1024],['0.25','1','4','16','64','256','1024']);bx.minorticks_off()
    bx.set_xlabel('equally spaced allowed knots per natural length');bx.set_title('Knots from a fixed list, number free',loc='left',fontsize=11.5)
    for a in(ax,bx): a.grid(axis='y',color='#e6e6e6',lw=.8);a.set_axisbelow(True)
    fig.tight_layout(rect=(0,.09,1,1));h,l=ax.get_legend_handles_labels();fig.legend(h,l,loc='lower center',ncol=5,frameon=False,fontsize=10);fig.savefig('loss.png',dpi=150)
