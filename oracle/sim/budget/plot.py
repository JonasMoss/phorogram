"""Figures from draws.csv.gz: ratios.png, budget.png, excess.png."""
import csv,gzip
import numpy as np
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
INK,MUTE,GRID='#191919','#666666','#e6e6e6'
RULES=[('adaptive residual','#257de0','o'),('string slope','#f47230','s'),('mixed slope','#00b894','D')]
plt.rcParams.update({'font.size':9,'text.color':INK,'axes.labelcolor':MUTE,'xtick.color':MUTE,'ytick.color':MUTE,'axes.edgecolor':GRID,
  'axes.spines.top':False,'axes.spines.right':False,'axes.grid':True,'grid.color':GRID,'grid.linewidth':.6,'axes.axisbelow':True})
with gzip.open('draws.csv.gz','rt') as f:
    head=next(f).strip().split(',');A=np.array([[float(z) for z in l.split(',')] for l in f])
def L(s,lam,n,k):return A[(A[:,0]==k)&(A[:,1]==n),head.index(f'{s} [{lam}]')]
LAWS=[1,2,3,4,6,7,8,9,11,12,13,14];NS=(100,500,2000)
fig,ax=plt.subplots(1,3,figsize=(10,4.6),sharey=True)
top=0
for a,n in zip(ax,NS):
    for (s,c,m),dy in zip(RULES,(-.22,0,.22)):
        r=[L(s,'1',n,k).mean()/L('spline','1',n,k).mean() for k in LAWS];top=max(top,max(r))
        a.scatter(r,np.arange(12)+dy,s=34,color=c,marker=m,label=s,edgecolor='white',linewidth=.8,zorder=3)
    a.axvline(1,color=INK,lw=1)
    for v in(1.25,1.5):a.axvline(v,color=MUTE,lw=1,ls=(0,(4,3)))
    a.set_xscale('log');a.set_xticks([.7,1,1.5,2,3,5],['0.7','1','1.5','2','3','5']);a.set_xticks([],minor=True)
    a.set_title(f'n = {n}'+(' (stress test)' if n==100 else ''),fontsize=10,loc='left');a.set_yticks(range(12),[f'law {k}' for k in LAWS]);a.grid(axis='x',visible=False);a.tick_params(length=0)
ax[0].invert_yaxis();ax[1].set_xlabel('mean loss divided by that of the spline histogram, at most $n^{1/3}$ bins (dashed: 1.25 and 1.50)')
fig.legend(*ax[0].get_legend_handles_labels(),loc='upper center',ncol=3,frameon=False);fig.tight_layout(rect=(0,0,1,.94));fig.savefig('ratios.png',dpi=170);plt.close(fig)
def logy(a):
    a.set_yscale('log');lo,hi=a.get_ylim();t=[v for v in(.2,.5,1,2,5,10,20,50,100) if lo<=v<=hi];a.set_yticks(t,[f'{v:g}' for v in t]);a.set_yticks([],minor=True)
lams=['0.5','1','2'];x=[.5,1,2]
for name,sub in(('budget',0),('excess',1)):
    fig,ax=plt.subplots(3,4,figsize=(10,7),sharex=True);n=2000
    for a,k in zip(ax.flat,LAWS):
        g=lambda s:[n**(2/3)*(L(s,l,n,k)-sub*L('oracle',l,n,k)).mean() for l in lams]
        if not sub:a.plot(x,g('oracle'),color='#a8a8a8',lw=2,label='best on the grid')
        a.plot(x,g('spline'),color=INK,lw=2,marker='o',ms=4,label='spline pilot')
        for s,c,m in RULES:a.plot(x,g(s),color=c,lw=2,marker=m,ms=4.5,label=s)
        a.set_xscale('log');a.set_xticks(x,['1/2','1','2']);a.set_xticks([],minor=True);(a.set_ylim(0) if sub else logy(a));a.set_title(f'law {k}',fontsize=9.5,loc='left');a.tick_params(length=0)
    h,l=ax[0,0].get_legend_handles_labels();fig.legend(h,l,loc='upper center',ncol=5,frameon=False)
    fig.supxlabel('$\\lambda$ (at most $\\lambda n^{1/3}$ bins), $n=2000$',fontsize=9,color=MUTE)
    fig.supylabel('$n^{2/3}$ mean loss'+(' above the best on the grid' if sub else ''),fontsize=9,color=MUTE)
    fig.tight_layout(rect=(0,0,1,.96));fig.savefig(name+'.png',dpi=170);plt.close(fig)
