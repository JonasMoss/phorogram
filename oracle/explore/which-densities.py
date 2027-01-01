"""Four densities with derivative 0 almost everywhere: the best number of pieces when a piece costs 1/n.
Draws which-densities.svg. Run: python3 which-densities.py (about 10 s)"""
import numpy as np
def build(k,signs,rho):
    "k levels. Pieces (length,height), then the total rise, which is 1"
    d=1/sum(signs);m=len(signs);gap=(1-m*rho)/(m-1);P=[(1.,.5)]
    for _ in range(k):
        out=[];v=0
        for i,s in enumerate(signs):
            out+=[(l*rho,v+s*d*y) for l,y in P];v+=s*d
            if i<m-1:out.append((gap,v))
        P=out
    return np.array(P).T
def best(L,Y,lam):
    N=len(L);F=np.zeros(N+1);K=np.zeros(N+1,int)
    for j in range(1,N+1):
        l=L[:j][::-1];y=Y[:j][::-1]-Y[j-1];w=np.cumsum(l);b=np.cumsum(l*y*y)-np.cumsum(l*y)**2/w
        c=F[j-1::-1]+b+lam;i=np.argmin(c);F[j]=c[i];K[j]=K[j-1-i]+1
    return F[N],K[N]
Z=(1,1,-1,1)
C={'A jump':np.array([[.5,.5],[0,1.]]),'Cantor function':build(10,(1,1),1/3),'Zigzag, ratio 1/16':build(5,Z,1/16),'Zigzag, ratio 1/8':build(5,Z,1/8)}

def steps(k,signs,rho):
    L,Y=build(k,signs,rho);e=np.r_[0,np.cumsum(L)];return np.repeat(e,2)[1:-1],np.repeat(Y,2)
if __name__=='__main__':
    import matplotlib;matplotlib.use('svg');import matplotlib.pyplot as plt
    from multiprocessing import Pool
    ns=10**np.arange(1,7.01,.1)
    with Pool(4) as p:R=np.array(p.starmap(best,[(*C[k],1/n) for k in C for n in ns])).reshape(4,-1,2)
    for k,r in zip(C,R):print(k,np.round(ns**(2/3)*r[:,0],2)[::10])
    INK,SOFT,GRID='#191919','#666666','#e4e4e4';COL=['#00b894','#257de0','#f47230','#6a4ce2']
    plt.rcParams.update({'font.family':'sans-serif','font.sans-serif':['Arial','Helvetica','DejaVu Sans'],'svg.fonttype':'none','svg.hashsalt':'x','font.size':9,
     'text.color':INK,'axes.labelcolor':SOFT,'xtick.color':SOFT,'ytick.color':SOFT,'axes.edgecolor':GRID,'axes.titlesize':10,'axes.titleweight':'bold','axes.titlelocation':'left'})
    fig=plt.figure(figsize=(9.4,6.6));G=fig.add_gridspec(2,1,height_ratios=[1,1.7],hspace=.38);t=G[0].subgridspec(1,4,wspace=.2);g=G[1].subgridspec(1,2,wspace=.5)
    def clean(a):
        for s in ('top','right','left'):a.spines[s].set_visible(False)
        a.tick_params(length=0);a.set_axisbelow(True)
    F=[(np.array([0,.5,.5,1]),np.array([0,0,1,1]))]+[steps(k,s,r) for k,s,r in ((7,(1,1),1/3),(4,Z,1/16),(4,Z,1/8))]
    for i,(k,(x,y)) in enumerate(zip(C,F)):
        ax=fig.add_subplot(t[i]);clean(ax);ax.plot(x,y,color=COL[i],lw=1.3);ax.set_title(k);ax.set_xticks([0,1]);ax.set_yticks([]);ax.set_xlim(0,1);ax.set_ylim(-.05,1.08)
    ax=fig.add_subplot(g[0]);clean(ax);ax.grid(axis='y',color=GRID,lw=.7)
    for k,r,c in zip(C,R,COL):
        y=ns**(2/3)*r[:,0];ax.plot(ns,y,color=c,lw=2);ax.annotate(k.replace('Zigzag, ratio','Zigzag').replace(' function',''),(ns[-1],y[-1]),xytext=(5,0),textcoords='offset points',va='center')
    ax.set_xscale('log');ax.set_xlim(10,1e7);ax.set_ylim(0,2.5);ax.tick_params(which='minor',length=0);ax.set_xlabel('n');ax.set_title('1. Loss times $n^{2/3}$')
    ax=fig.add_subplot(g[1]);clean(ax);B=[('Lipschitz',3.2,INK),('Square root of x, near 0',2,INK),('Fourth root of x, near 0',4/3,INK),('A jump',1,COL[0]),('Cantor function',1,COL[1]),('Zigzag 1/16',2/3,COL[2]),('Zigzag 1/8',.5,COL[3])]
    for i,(n,p,c) in enumerate(B):ax.barh(-i,p,height=.5,color='#b9bec6' if c==INK else c)
    ax.set_yticks([-i for i in range(7)],[b[0] for b in B]);ax.set_xlim(0,2.5);ax.set_ylim(-6.6,1.1)
    for p,n in ((2/3,'2/3'),(1,'BV'),(2,'$H^1$')):ax.axvline(p,color=INK if p<1 else '#b0b0b0',lw=1,ls='-' if p<1 else '--');ax.text(p,.55,' '+n,va='bottom')
    ax.set_xticks([0,1,2]);ax.set_xlabel('p');ax.set_title('2. The p for which $V_p$ is finite')
    fig.savefig('which-densities.svg',bbox_inches='tight',metadata={'Date':None})
