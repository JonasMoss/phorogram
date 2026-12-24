"""Read the rep-0 diagnostic dump from affine.cpp at n=100000, seed 731."""
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
import sys

d = pd.read_csv(sys.argv[1],names=['rule','x','k'])
blue,red,ink = '#146f78','#c24927','#183242'
fig = plt.figure(figsize=(11,6.6))
fig.patch.set_facecolor('white')
fig.text(.072,.926,'Where did the extra 838 bins go?',size=21,weight='bold',color=ink)
fig.text(.072,.872,'One sample of 100,000 observations  •  Known linear density  •  Same greedy splitting tree',color=ink,size=12)
ax = fig.add_axes([.076,.41,.884,.36])
ticks = fig.add_axes([.076,.23,.884,.125],sharex=ax)
for rule,color,y,title in [('stop',blue,.75,'Stop early'),('split',red,.25,'Keep splitting')]:
    h = d[d.rule==rule]
    w = np.diff(h.x)
    height = np.diff(h.k)/1e5/w
    u = np.repeat(h.x.to_numpy(),2)[1:-1]
    error = np.repeat(height,2) - .5 - u
    ax.plot(u,100*error,color=color,lw=2.7 if rule=='stop' else 1,alpha=.9,
            label=f'{title}   ·   {sum(np.diff(h.k)>0):,} bins')
    ticks.vlines(h.x[1:-1],y-.18,y+.18,color=color,lw=.65,alpha=.8)
ax.axhline(0,lw=.7,color=ink,zorder=-1)
ax.set_xlim(0,1)
ax.legend(loc='lower left',bbox_to_anchor=(0,1.01),ncol=2,frameon=False,borderaxespad=0)
ax.set_ylabel('Height error × 100',color=ink)
ax.tick_params(bottom=False,labelbottom=False)
ticks.set_yticks([.75,.25],['82','920'])
ticks.set_xlabel('Position on the unit interval',color=ink)
for a in [ax,ticks]:
    a.spines[:].set_visible(False)
    a.tick_params(length=0,colors=ink,pad=6)
    a.set_facecolor('#f4f6f7')
fig.text(.076,.095,'Each tick marks a cut. Most new cuts cluster where the two fits nearly agree.',size=12,color=ink)
fig.text(.076,.045,'The 82-bin fit has 0.73% more squared error. Both fits have 28 bins longer than half a natural length.',size=11,color=ink)
fig.savefig('greedy.png',dpi=160)
