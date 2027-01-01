"""Equal bins against free widths for Beta(a,b) densities. Draws ../../entries/equal-free-beta.svg. Run: python3 beta.py"""
import numpy as np, matplotlib
matplotlib.use('svg');import matplotlib.pyplot as plt
from scipy.special import betaln
from scipy.stats import beta as Be
Y=np.linspace(-150,150,300001);LX=-np.logaddexp(0,-Y);L1=-np.logaddexp(0,Y)  # x = 1/(1+e^-y), log x and log(1-x)
def ratio(a,b):
    "R^(1/3)/J. R is infinite if a or b is at most 3/2 and not 1"
    if any(c<=1.5 and c!=1 for c in (a,b)):return np.inf
    g=np.abs((a-1)*np.exp(L1)-(b-1)*np.exp(LX));e=-2*betaln(a,b)+(2*a-3)*LX+(2*b-3)*L1
    return np.trapezoid(np.exp(e)*g*g,Y)**(1/3)/np.trapezoid(np.exp(2/3*e+LX+L1)*g**(2/3),Y)
U=np.linspace(-40,40,40001);XU=1/(1+np.exp(-U));ZU=1/(1+np.exp(U))
def places(a,b):
    "share of int theta below x"
    th=(np.exp(-betaln(a,b)+(a-3)*np.log(XU)+(b-3)*np.log(ZU))*((a-1)*ZU-(b-1)*XU)**2)**(1/3)*XU*ZU
    T=np.concatenate([[0],np.cumsum((th[1:]+th[:-1])/2)]);return T/T[-1]
KS=np.unique(np.geomspace(1,3000,220).astype(int))
def risk(a,b,e,n):
    p=np.diff(Be.cdf(e,a,b));h=np.diff(e);p,h=p[h>0],h[h>0]
    return np.exp(betaln(2*a-1,2*b-1)-2*betaln(a,b))-np.sum(p*p/h)+np.sum(p*(1-p)/h)/n
def best(a,b,n):
    T=places(a,b)
    def free(k):
        e=np.interp(np.linspace(0,1,k+1),T,XU);e[0],e[-1]=0,1;return e
    return min((risk(a,b,np.linspace(0,1,k+1),n),k) for k in KS),min((risk(a,b,free(k),n),k) for k in KS),free
if __name__=='__main__':
    for p in [(2,2),(3,1),(1.25,1.25),(1.25,3),(1.6,2),(2,5),(5,5),(2,20)]:
        print(p,'limit %.3f'%ratio(*p),*['n=1e%d: %.2f'%(k,(lambda r:r[0][0]/r[1][0])(best(*p,10**k))) for k in (3,4,6)])
    B,O,A,V,INK,SOFT,GRID='#257de0','#f47230','#00b894','#6a4ce2','#191919','#666666','#e4e4e4'
    plt.rcParams.update({'font.family':'sans-serif','font.sans-serif':['Arial','Helvetica','DejaVu Sans'],'svg.fonttype':'none','svg.hashsalt':'x','font.size':9,
     'text.color':INK,'axes.labelcolor':SOFT,'xtick.color':SOFT,'ytick.color':SOFT,'axes.edgecolor':GRID,'axes.titlesize':10,'axes.titleweight':'bold','axes.titlelocation':'left'})
    fig=plt.figure(figsize=(9.4,7));G=fig.add_gridspec(2,1,height_ratios=[1,1.9],hspace=.42);t=G[0].subgridspec(1,4,wspace=.25);g=G[1].subgridspec(1,2,wspace=.3)
    def clean(a):
        for s in ('top','right','left'):a.spines[s].set_visible(False)
        a.tick_params(length=0);a.grid(axis='y',color=GRID,lw=.7);a.set_axisbelow(True)
    for i,p in enumerate([(3,1),(5,5),(2,2),(1.6,8)]):
        ax=fig.add_subplot(t[i]);clean(ax);ax.grid(False);ax.set_yticks([]);E,K,free=best(*p,1000);e=free(K[1]);H=np.diff(Be.cdf(e,*p))/np.diff(e)
        ax.stairs(H,e,fill=True,color=B,alpha=.25);ax.stairs(H,e,color=B,lw=.9);ax.vlines(e[1:-1],0,np.minimum(H[1:],H[:-1]),color=B,lw=.7);x=np.linspace(0,1,600);ax.plot(x,Be.pdf(x,*p),color=INK,lw=.9)
        ax.set_xlim(0,1);ax.set_ylim(0);ax.set_xticks([0,.5,1],['0','½','1']);ax.set_title('Beta(%g, %g)'%p);ax.set_xlabel('equal over free: %.2f'%ratio(*p))
    ax=fig.add_subplot(g[0]);m=np.geomspace(1.505,20,70);Z=np.array([[ratio(a,b) for a in m] for b in m])
    from matplotlib.colors import ListedColormap,BoundaryNorm
    lev=[1,1.15,1.25,1.5,2,3,20];cm=ListedColormap(['#cce3fd','#9dc8f7','#6aabf1','#338ced','#1b64be','#0e3d7e'])
    ax.contourf(m,m,Z,levels=lev,cmap=cm,norm=BoundaryNorm(lev,6));ax.contour(m,m,Z,levels=lev[1:-1],colors='white',linewidths=.8)
    ax.set_xscale('log');ax.set_yscale('log');ax.set_xlim(1.2,20);ax.set_ylim(1.2,20)
    from matplotlib.ticker import NullLocator
    for s in (ax.xaxis,ax.yaxis):s.set_minor_locator(NullLocator())
    ax.set_xticks([1.5,2,3,5,10,20],['1.5','2','3','5','10','20']);ax.set_yticks([1.5,2,3,5,10,20],['1.5','2','3','5','10','20']);ax.tick_params(length=0)
    for s in ax.spines.values():s.set_visible(False)
    ax.set_facecolor('#efefef');ax.text(1.22,1.33,'infinite',color=SOFT,va='center');ax.set_xlabel('a');ax.set_ylabel('b',rotation=0);ax.set_title('1. Loss, equal over free')
    h=[plt.Rectangle((0,0),1,1,color=cm(i)) for i in range(6)];ax.legend(h,['below 1.15','to 1.25','to 1.5','to 2','to 3','above 3'],ncol=3,frameon=False,loc='upper center',bbox_to_anchor=(.5,-.13),handlelength=1)
    ax=fig.add_subplot(g[1]);clean(ax);b=np.geomspace(1.505,50,160)
    for a,col in ((1.6,O),(2,B),(3,A),(5,V)):
        y=[ratio(a,c) for c in b];ax.plot(b,y,color=col,lw=2);ax.annotate('a = %g'%a,(b[-1],y[-1]),xytext=(5,{5:-6}.get(a,0)),textcoords='offset points',va='center')
    ax.set_xscale('log');ax.xaxis.set_minor_locator(NullLocator());ax.set_xticks([1.5,2,3,5,10,20,50],['1.5','2','3','5','10','20','50']);ax.set_ylim(1,3);ax.set_xlim(1.5,50);ax.set_xlabel('b');ax.set_title('2. The same, with a fixed')
    fig.savefig('../../entries/equal-free-beta.svg',bbox_inches='tight',metadata={'Date':None})
