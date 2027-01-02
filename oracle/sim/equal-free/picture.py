"""Draws ../../entries/equal-free.svg. Run: python3 picture.py"""
import numpy as np, matplotlib
matplotlib.use('svg');import matplotlib.pyplot as plt
from ratio import *
B,O,A,INK,SOFT,GRID='#257de0','#f47230','#00b894','#191919','#666666','#e4e4e4'
plt.rcParams.update({'font.family':'sans-serif','font.sans-serif':['Arial','Helvetica','DejaVu Sans'],'svg.fonttype':'none','svg.hashsalt':'x','font.size':9,
 'text.color':INK,'axes.labelcolor':SOFT,'xtick.color':SOFT,'ytick.color':SOFT,'axes.edgecolor':GRID,'axes.titlesize':10,'axes.titleweight':'bold','axes.titlelocation':'left'})
fig=plt.figure(figsize=(9,7.6));g=fig.add_gridspec(2,2,height_ratios=[1,1.35],hspace=.38,wspace=.42)
def clean(a,x=False):
    for s in ('top','right','left'):a.spines[s].set_visible(False)
    a.tick_params(length=0);a.grid(axis='x' if x else 'y',color=GRID,lw=.7);a.set_axisbelow(True)
n=1000;c=mw()['Strongly skewed'];
def kedges(k):
    x=grid(c);x=x[(x>=span(c)[0])&(x<=span(c)[1])];f,d=ff(c,x);T=np.concatenate([[0],np.cumsum(np.diff(x)*((d*d/f)**(1/3))[1:])]);return np.interp(np.linspace(0,1,k+1),T/T[-1],x)
E,K=equal(c,n),kog(c,n)
rng=np.random.default_rng(1);j=rng.integers(0,8,n);X=rng.normal(c[j,1],c[j,2])  # one sample; all weights are 1/8
def count(e):return int(((e[1:]>-3.3)&(e[:-1]<3)).sum())
for i,(e,r,col,name) in enumerate([(np.linspace(*span(c),E[1]+1),E[0],O,'equal bins'),(kedges(K[1]),K[0],B,'bins of free width')]):
    ax=fig.add_subplot(g[0,i]);clean(ax)
    H=np.histogram(X,e)[0]/n/np.diff(e);ax.stairs(H,e,fill=True,color=col,alpha=.25);ax.stairs(H,e,color=col,lw=.9)
    x=np.linspace(-3.3,3,2000);ax.plot(x,ff(c,x)[0],color=INK,lw=.9)
    ax.set_xlim(-3.3,3);ax.set_ylim(0,1.6);ax.set_title(f'{"12"[i]}. The best {name}, n = 1000');ax.set_xlabel(f'mean loss {r:.4f}');print(name,r,count(e))
ax=fig.add_subplot(g[1,0]);clean(ax);q=np.linspace(0,1,2001)
for s,col,d in ((3,A,-15),(10,B,-34),(30,O,3)):
    y=two_peaks(q,s);j=y.argmax();ax.plot(q,y,color=col,lw=2);ax.annotate(f'{s} times as narrow',(q[j],y[j]),xytext=({3:-30,10:-22,30:8}[s],d),textcoords='offset points',color=INK)
ax.set_ylim(1,3.6);ax.set_xlim(0,1);ax.set_title('3. Two normal peaks far apart');ax.set_xlabel('share of the observations in the narrow peak');ax.set_ylabel('loss, equal over free')
ax=fig.add_subplot(g[1,1]);clean(ax,True)
rows=[]
for k,c in mw().items():
    R,J=RJ(c);rows.append((R**(1/3)/J,equal(c,n)[0]/kog(c,n)[0],k))
rows.sort();y=np.arange(len(rows))
ax.hlines(y,[min(r[:2]) for r in rows],[max(r[:2]) for r in rows],color=GRID,lw=2)
ax.scatter([r[1] for r in rows],y,s=34,facecolor='white',edgecolor=O,lw=1.6,zorder=3,label='n = 1000');ax.scatter([r[0] for r in rows],y,s=34,color=B,zorder=3,label='limit')
ax.axvline(1,color=SOFT,lw=.8);ax.set_yticks(y,[r[2] for r in rows]);ax.set_xlim(.9,2.5);ax.set_title('4. Fifteen test densities');ax.set_xlabel('loss, equal over free');ax.legend(frameon=False,loc='lower right')
fig.savefig('../../entries/equal-free.svg',bbox_inches='tight',metadata={'Date':None})
